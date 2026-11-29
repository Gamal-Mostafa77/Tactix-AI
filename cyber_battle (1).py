"""
Cyber Battle - Educational Network Simulation (random-network version)

A closed, turn-based graph game. It does NOT connect to or attack real networks.

  Hacker   : moves one step per turn along the virtual network (Start -> Server)
  Defender : blocks one node per turn (never Start, Server or the hacker's node)

Every new game builds a NEW random network (different shape, different number
of nodes). Both agents are played by Minimax + Alpha-Beta pruning (with BFS
checking the routes). You can also play as the Hacker or the Defender yourself.

Run: python cyber_battle.py
"""

import math
import random
import tkinter as tk
from tkinter import ttk
from collections import deque

# =====================================================================
# 1) Constants
# =====================================================================
START, TARGET = "Start", "Server"
HACKER, DEFENDER = "H", "D"

WIN_SCORE = 10_000        # base score of a finished (won / lost) position
DEFAULT_DEPTH = 6         # search depth in plies (one ply = one move)
MAX_DEPTH = 8
MAX_PLIES = 80            # safety cap so a game can never run forever
ROUTE_CAP = 5             # evaluate() stops counting routes after this many

# --- balance levels -----------------------------------------------------
# max_blocks : how many nodes the Defender may block in total (None = unlimited)
# winner     : who wins with PERFECT play on the generated network
#              ("defender", "hacker", or None = random for every new game)
LEVELS = {
    "متوازن":          {"max_blocks": 3,    "winner": None},
    "الـ Defender أقوى": {"max_blocks": None, "winner": "defender"},
    "الـ Hacker أقوى":   {"max_blocks": 2,    "winner": "hacker"},
}
DEFAULT_LEVEL = "متوازن"
STATS_GAMES = 50               # games played by the statistics button
AI_REPLY_MS = 500              # delay before the AI answers a human move
MODE_AI, MODE_HACKER, MODE_DEFENDER = "ai", "hacker", "defender"
MODES = [("AI ضد AI", MODE_AI), ("ألعب كـ Hacker", MODE_HACKER),
         ("ألعب كـ Defender", MODE_DEFENDER)]

# --- random network settings (change them to make games easier / harder) ---
MIN_INNER, MAX_INNER = 6, 10   # nodes between Start and Server  -> 8..12 total
MAX_PER_LAYER = 4
MIN_LAYERS = 3                 # >= 3 layers -> the hacker needs at least 4 steps
EXTRA_LINK_P = 0.30            # chance of an extra link between two layers
SIDE_LINK_P = 0.25             # chance of a link inside the same layer
MAX_LINKS_PER_NODE = 2.0       # reject networks that are too dense
LETTERS = "ABCDEFGHIJKLMNOP"

CANVAS_W, CANVAS_H = 740, 460
X_MIN, X_MAX = 70, 670
Y_MIN, Y_MAX = 60, 380

# The original fixed network, used only as a fallback.
CLASSIC_GRAPH = {
    "Start": ["A", "B"], "A": ["Start", "C", "D"], "B": ["Start", "D", "E"],
    "C": ["A", "F"], "D": ["A", "B", "F", "G"], "E": ["B", "G"],
    "F": ["C", "D", "Server"], "G": ["D", "E", "Server"],
    "Server": ["F", "G"],
}
CLASSIC_POSITIONS = {
    "Start": (70, 220), "A": (190, 110), "B": (190, 330), "C": (340, 55),
    "D": (340, 220), "E": (340, 385), "F": (500, 110), "G": (500, 330),
    "Server": (660, 220),
}


# =====================================================================
# 2) The virtual network
# =====================================================================
class Network:
    """An undirected graph + screen positions + cached path computations."""

    def __init__(self, graph, positions, seed=None):
        self.graph = {node: tuple(nbs) for node, nbs in graph.items()}
        self.positions = positions
        self.seed = seed
        self.start, self.target = START, TARGET
        self.inner = [n for n in self.graph if n not in (START, TARGET)]
        self.edges = sorted(
            {tuple(sorted((a, b))) for a, nbs in self.graph.items() for b in nbs}
        )
        self._dist_cache = {}
        self._route_cache = {}
        self.solutions = {}          # cache for solve_exact()
        self.validate()

    def validate(self):
        """Every link must exist in both directions and point to a real node."""
        for node, nbs in self.graph.items():
            for nxt in nbs:
                if nxt not in self.graph:
                    raise ValueError(f"{node} points to unknown node {nxt}")
                if node not in self.graph[nxt]:
                    raise ValueError(f"link {node}-{nxt} is not symmetric")
        if START not in self.graph or TARGET not in self.graph:
            raise ValueError("network needs a Start and a Server node")

    def shortest_distance(self, start, blocked):
        """BFS: length of the shortest path start -> Server (inf if none)."""
        key = (start, blocked)
        if key in self._dist_cache:
            return self._dist_cache[key]

        result = math.inf
        if start not in blocked and self.target not in blocked:
            queue = deque([(start, 0)])
            seen = {start}
            while queue:
                node, dist = queue.popleft()
                if node == self.target:
                    result = dist
                    break
                for nxt in self.graph[node]:
                    if nxt not in blocked and nxt not in seen:
                        seen.add(nxt)
                        queue.append((nxt, dist + 1))
        self._dist_cache[key] = result
        return result

    def count_routes(self, start, blocked, limit=ROUTE_CAP):
        """DFS: how many different simple paths are open (stops at `limit`)."""
        key = (start, blocked)
        if key in self._route_cache:
            return self._route_cache[key]

        count = 0

        def dfs(node, visited):
            nonlocal count
            if count >= limit:
                return
            if node == self.target:
                count += 1
                return
            for nxt in self.graph[node]:
                if nxt not in blocked and nxt not in visited:
                    dfs(nxt, visited | {nxt})

        if start not in blocked:
            dfs(start, frozenset([start]))
        self._route_cache[key] = count
        return count


def _drawing_is_clean(net, margin=27):
    """Nodes must not overlap and no link may pass through a node it does not touch."""
    names = list(net.positions)
    for i, a in enumerate(names):
        for b in names[i + 1:]:
            (x1, y1), (x2, y2) = net.positions[a], net.positions[b]
            if math.hypot(x1 - x2, y1 - y2) < 2 * margin:
                return False
    for a, b in net.edges:
        (x1, y1), (x2, y2) = net.positions[a], net.positions[b]
        dx, dy = x2 - x1, y2 - y1
        for node, (px, py) in net.positions.items():
            if node in (a, b):
                continue
            t = ((px - x1) * dx + (py - y1) * dy) / (dx * dx + dy * dy)
            t = max(0.0, min(1.0, t))
            if math.hypot(px - (x1 + t * dx), py - (y1 + t * dy)) < margin:
                return False
    return True


def _build_random_network(rng, seed):
    """One attempt at building a layered random network (may be rejected)."""
    n_inner = rng.randint(MIN_INNER, MAX_INNER)

    # How many layers fit this many nodes (2..MAX_PER_LAYER nodes per layer)?
    # With fewer than MIN_LAYERS the hacker is almost impossible to stop.
    options = [k for k in (3, 4) if 2 * k <= n_inner <= MAX_PER_LAYER * k]
    layer_count = rng.choice(options)
    sizes = [2] * layer_count
    for _ in range(n_inner - 2 * layer_count):
        free = [i for i, s in enumerate(sizes) if s < MAX_PER_LAYER]
        sizes[rng.choice(free)] += 1

    names = iter(LETTERS)
    layers = [[START]]
    layers += [[next(names) for _ in range(size)] for size in sizes]
    layers += [[TARGET]]

    links = {node: set() for layer in layers for node in layer}

    def link(a, b):
        links[a].add(b)
        links[b].add(a)

    for upper, lower in zip(layers, layers[1:]):
        for u in upper:                      # every node has a way forward
            link(u, rng.choice(lower))
        for v in lower:                      # ...and a way back
            if not any(v in links[u] for u in upper):
                link(rng.choice(upper), v)
        for u in upper:                      # some extra random links
            for v in lower:
                if rng.random() < EXTRA_LINK_P:
                    link(u, v)
    for layer in layers[1:-1]:               # a few links inside a layer
        for a, b in zip(layer, layer[1:]):
            if rng.random() < SIDE_LINK_P:
                link(a, b)

    # Screen positions: one column per layer, nodes spread vertically.
    positions = {}
    last = len(layers) - 1
    for i, layer in enumerate(layers):
        x = X_MIN + (X_MAX - X_MIN) * i / last
        k = len(layer)
        step = 0 if k == 1 else min(110, (Y_MAX - Y_MIN) / (k - 1))
        for j, node in enumerate(layer):
            y = (Y_MIN + Y_MAX) / 2 + (j - (k - 1) / 2) * step
            if node not in (START, TARGET):
                x_j, y_j = rng.randint(-12, 12), rng.randint(-10, 10)
            else:
                x_j = y_j = 0
            positions[node] = (int(x + x_j), int(y + y_j))

    net = Network({n: sorted(nb) for n, nb in links.items()}, positions, seed)

    # --- quality checks: not too simple, not too complex ---
    if len(net.edges) > MAX_LINKS_PER_NODE * len(net.graph):
        return None                          # too many links
    for node in net.inner:                   # no single point of failure
        if net.shortest_distance(START, frozenset([node])) == math.inf:
            return None
    if not _drawing_is_clean(net):           # readable picture
        return None
    return net


def generate_network(seed=None, max_blocks=None, winner="defender"):
    """
    Return a brand-new random network (same seed -> same network).

    `winner` decides who must win with PERFECT play (checked with solve_exact):
      "defender" -> the Defender has a winning strategy (a fair, winnable game),
      "hacker"   -> the Hacker wins even against a perfect Defender,
      None       -> any valid network is accepted.
    If the block limit is 1, the Defender cannot win, so that check is skipped.
    """
    if seed is None:
        seed = random.randrange(100_000)
    if winner == "defender" and max_blocks == 1:
        winner = None
    want = {"defender": -1, "hacker": 1}.get(winner)
    fallback = None
    for attempt in range(300):
        rng = random.Random(seed * 1000 + attempt)
        net = _build_random_network(rng, seed)
        if net is None:
            continue
        if want is None:
            return net
        start_state = (net.start, frozenset(), HACKER)
        if solve_exact(net, start_state, max_blocks) == want:
            return net
        fallback = fallback or net
    return fallback or Network(CLASSIC_GRAPH, CLASSIC_POSITIONS, seed)


# =====================================================================
# 3) Game logic (pure functions - no GUI code here)
#    state = (hacker_position, frozenset(blocked_nodes), whose_turn)
# =====================================================================
def legal_actions(net, state, max_blocks=None):
    """Actions are ('move', node), ('block', node) or ('pass', None)."""
    pos, blocked, turn = state
    if turn == HACKER:
        return [("move", n) for n in net.graph[pos] if n not in blocked]

    if max_blocks is not None and len(blocked) >= max_blocks:
        return [("pass", None)]
    choices = [("block", n) for n in net.inner if n not in blocked and n != pos]
    return choices or [("pass", None)]


def apply_action(state, action):
    """Return the new state; the turn always switches to the other player."""
    pos, blocked, turn = state
    kind, node = action
    if kind == "move":
        pos = node
    elif kind == "block":
        blocked = blocked | {node}
    return (pos, blocked, DEFENDER if turn == HACKER else HACKER)


def terminal_value(net, state, depth_left):
    """
    Score of a finished game, or None if the game goes on.
    depth_left is added so the AI prefers FAST wins and SLOW losses.
    """
    pos, blocked, _ = state
    if pos == net.target:
        return WIN_SCORE + depth_left            # Hacker wins
    if net.shortest_distance(pos, blocked) == math.inf:
        return -(WIN_SCORE + depth_left)         # Defender wins
    return None


def evaluate(net, state):
    """Heuristic at the search horizon: positive = good for the Hacker."""
    pos, blocked, _ = state
    dist = net.shortest_distance(pos, blocked)
    if dist == math.inf:
        return -WIN_SCORE
    routes = net.count_routes(pos, blocked)
    return -10 * dist + 2 * routes


def ordered_actions(net, state, max_blocks=None):
    """
    Move ordering: try the most promising moves first so that alpha-beta
    can cut more branches.
      Hacker   -> moves that bring it closest to the server first.
      Defender -> blocks that hurt the hacker most first (distance = inf).
    """
    actions = legal_actions(net, state, max_blocks)

    def distance_after(action):
        child = apply_action(state, action)
        return net.shortest_distance(child[0], child[1])

    return sorted(actions, key=distance_after, reverse=(state[2] == DEFENDER))


def minimax(net, state, depth, alpha, beta, stats, max_blocks=None, use_pruning=True):
    """Minimax with optional alpha-beta pruning. Returns (value, best_action)."""
    stats["visited"] += 1

    terminal = terminal_value(net, state, depth)
    if terminal is not None:
        return terminal, None
    if depth == 0:
        return evaluate(net, state), None

    actions = ordered_actions(net, state, max_blocks)
    if not actions:                      # should not happen, but stay safe
        return evaluate(net, state), None

    if state[2] == HACKER:               # Hacker maximizes the score
        best_value, best_action = -math.inf, None
        for action in actions:
            child = apply_action(state, action)
            value, _ = minimax(net, child, depth - 1, alpha, beta, stats,
                               max_blocks, use_pruning)
            if value > best_value:
                best_value, best_action = value, action
            alpha = max(alpha, best_value)
            if use_pruning and beta <= alpha:
                stats["pruned"] += 1
                break
        return best_value, best_action

    # Defender minimizes the score
    best_value, best_action = math.inf, None
    for action in actions:
        child = apply_action(state, action)
        value, _ = minimax(net, child, depth - 1, alpha, beta, stats,
                           max_blocks, use_pruning)
        if value < best_value:
            best_value, best_action = value, action
        beta = min(beta, best_value)
        if use_pruning and beta <= alpha:
            stats["pruned"] += 1
            break
    return best_value, best_action


def choose_ai_action(net, state, depth=DEFAULT_DEPTH, max_blocks=None,
                     use_pruning=True):
    """Run the search for whoever's turn it is. Returns (action, value, stats)."""
    stats = {"visited": 0, "pruned": 0}
    value, action = minimax(net, state, depth, -math.inf, math.inf, stats,
                            max_blocks, use_pruning)
    return action, value, stats


def solve_exact(net, state, max_blocks=None):
    """
    Exact result of the game from `state` with PERFECT play by both sides and
    no depth limit: +1 = the Hacker wins, -1 = the Defender wins.
    (The game is short - every Hacker move is followed by a new block - so
    memoization makes this instant even for 12 nodes.)
    """
    key = (max_blocks, state)
    if key in net.solutions:
        return net.solutions[key]

    terminal = terminal_value(net, state, 0)
    if terminal is not None:
        value = 1 if terminal > 0 else -1
    else:
        actions = legal_actions(net, state, max_blocks)
        if state[2] == DEFENDER and actions == [("pass", None)]:
            value = 1        # Defender can never block again: Hacker just walks
        else:
            values = [solve_exact(net, apply_action(state, a), max_blocks)
                      for a in actions]
            value = max(values) if state[2] == HACKER else min(values)
    net.solutions[key] = value
    return value


def defender_can_win(net, max_blocks=None):
    return solve_exact(net, (net.start, frozenset(), HACKER), max_blocks) < 0


def describe_value(value):
    """Human-readable meaning of a minimax value."""
    if value is None or value in (math.inf, -math.inf):
        return "-"
    if value >= WIN_SCORE:
        return "فوز مضمون للـ Hacker"
    if value <= -WIN_SCORE:
        return "فوز مضمون للـ Defender"
    return f"{value:+d}"


def game_result(net, state, plies):
    """None while the game goes on, else "hacker" | "defender" | "timeout"."""
    pos, blocked, _ = state
    if pos == net.target:
        return "hacker"
    if net.shortest_distance(pos, blocked) == math.inf:
        return "defender"
    if plies >= MAX_PLIES:
        return "timeout"
    return None


def generate_for_level(level):
    """Build a network for a balance level. Returns (network, block limit)."""
    cfg = LEVELS[level]
    winner = cfg["winner"] or random.choice(["defender", "hacker"])
    return generate_network(max_blocks=cfg["max_blocks"], winner=winner), cfg["max_blocks"]


def play_ai_game(net, max_blocks, depth=DEFAULT_DEPTH):
    """Let Minimax + Alpha-Beta play both sides. Returns (winner, moves)."""
    state = (net.start, frozenset(), HACKER)
    plies = 0
    while True:
        result = game_result(net, state, plies)
        if result is not None:
            return result, plies
        action, _, _ = choose_ai_action(net, state, depth, max_blocks)
        if action is None:
            return "defender", plies
        state = apply_action(state, action)
        plies += 1


def simulate_games(level, games, progress=None):
    """Play `games` AI-vs-AI games on fresh networks. Returns (counts, avg moves)."""
    counts = {"hacker": 0, "defender": 0, "timeout": 0}
    total_plies = 0
    for i in range(games):
        net, max_blocks = generate_for_level(level)
        winner, plies = play_ai_game(net, max_blocks)
        counts[winner] += 1
        total_plies += plies
        if progress:
            progress(i + 1, games)
    return counts, total_plies / games


def rules_text():
    """The game rules shown to the player before the game starts."""
    limits = "، ".join(
        f"{name}: " + ("غير محدود" if cfg["max_blocks"] is None else str(cfg["max_blocks"]))
        for name, cfg in LEVELS.items()
    )
    return "\n\n".join([
        "الهدف: الـ Hacker لازم يوصل من Start إلى Server، "
        "والـ Defender لازم يقفل كل الطرق قدامه.",
        "الأدوار: بيلعبوا بالتناوب، والـ Hacker هو اللي يبدأ.",
        "حركة الـ Hacker: ينتقل لعقدة مجاورة غير محظورة، خطوة واحدة في الدور.",
        "حركة الـ Defender: يحظر عقدة واحدة في الدور، ومينفعش يحظر "
        "Start أو Server أو العقدة اللي واقف عليها الـ Hacker.",
        f"حد الحظر (حسب المستوى): {limits}. بعد الوصول للحد بيعدّي الـ Defender دوره.",
        f"الفوز: الـ Hacker يكسب لو وصل للسيرفر. الـ Defender يكسب لو كل الطرق "
        f"اتقفلت، أو لو عدّت {MAX_PLIES} حركة من غير ما الـ Hacker يوصل.",
        "اللعب بنفسك: اختار \"ألعب كـ Hacker\" أو \"ألعب كـ Defender\" واضغط على "
        "العقد المضيئة بالأخضر. زرار التلميح بيقترح أفضل حركة.",
    ])


# =====================================================================
# 4) Graphical interface
# =====================================================================
BG = "#101827"
PANEL = "#172338"
AUTO_DELAY_MS = 800


class CyberBattleApp:
    def __init__(self, root):
        self.root = root
        self.root.title("Cyber Battle - AI Network Simulation")
        self.root.geometry("1010x800")
        self.root.configure(bg=BG)

        self.level_var = tk.StringVar(value=DEFAULT_LEVEL)
        self.mode_var = tk.StringVar(value=MODE_AI)
        self.auto_running = False
        self.auto_job = None
        self.reply_job = None
        self.net = None
        self.max_blocks = None

        self.reset_game(new_network=True)
        self.build_widgets()
        self.draw()
        self.show_rules(wait=True)     # the game starts after the player closes this
        self.schedule_next()

    # ---------------- setup ----------------
    def build_widgets(self):
        tk.Label(
            self.root, text="CYBER BATTLE  |  Hacker vs Defender",
            font=("Arial", 19, "bold"), fg="#e8f1ff", bg=BG
        ).pack(pady=(12, 4))

        body = tk.Frame(self.root, bg=BG)
        body.pack(pady=6)

        self.canvas = tk.Canvas(
            body, width=CANVAS_W, height=CANVAS_H, bg=PANEL, highlightthickness=0
        )
        self.canvas.pack(side="left", padx=(10, 8))
        self.canvas.bind("<Button-1>", self.on_click)

        side = tk.Frame(body, bg=BG)
        side.pack(side="left", fill="y", padx=(0, 10))
        tk.Label(side, text="سجل الحركات", font=("Arial", 11, "bold"),
                 fg="#e8f1ff", bg=BG).pack(pady=(0, 4))
        self.log = tk.Listbox(
            side, width=22, height=22, bg=PANEL, fg="#dbe7f7",
            font=("Consolas", 10), relief="flat", highlightthickness=0,
            activestyle="none"
        )
        self.log.pack(fill="y", expand=True)

        self.status = tk.Label(
            self.root, text="", font=("Arial", 12, "bold"), fg="#ffffff", bg=BG
        )
        self.status.pack(pady=(6, 2))
        self.metrics = tk.Label(
            self.root, text="", font=("Arial", 10), fg="#b9c9df", bg=BG,
            justify="center"
        )
        self.metrics.pack(pady=2)

        # --- balance level + who plays ---
        settings = tk.Frame(self.root, bg=BG)
        settings.pack(pady=(8, 2))
        tk.Label(settings, text="مستوى التوازن:", fg="#e8f1ff",
                 bg=BG).pack(side="left", padx=4)
        level_box = ttk.Combobox(settings, values=list(LEVELS), width=16,
                                 state="readonly", textvariable=self.level_var)
        level_box.pack(side="left", padx=(0, 18))
        level_box.bind("<<ComboboxSelected>>", lambda _event: self.new_game())
        for text, value in MODES:
            tk.Radiobutton(
                settings, text=text, value=value, variable=self.mode_var,
                command=self.replay, fg="#e8f1ff", bg=BG, selectcolor="#29415f",
                activebackground=BG, activeforeground="#ffffff"
            ).pack(side="left", padx=6)
        tk.Button(
            settings, text="القواعد", command=self.show_rules,
            font=("Arial", 10, "bold"), bg="#46556b", fg="white",
            relief="flat", padx=10, pady=4
        ).pack(side="left", padx=(14, 0))

        # --- buttons ---
        controls = tk.Frame(self.root, bg=BG)
        controls.pack(pady=8)
        self.make_button(controls, "الخطوة التالية (AI)", self.next_turn, "#2474d2")
        self.auto_btn = self.make_button(controls, "تشغيل تلقائي",
                                         self.toggle_auto, "#168b68")
        self.make_button(controls, "تلميح", self.show_hint, "#c98a12")
        self.make_button(controls, "لعبة جديدة", self.new_game, "#8a4fd3")
        self.make_button(controls, "إعادة نفس الشبكة", self.replay, "#46556b")
        self.make_button(controls, f"إحصائيات ({STATS_GAMES} لعبة)",
                         self.show_stats, "#b03a5b")

    @staticmethod
    def make_button(parent, text, command, color):
        button = tk.Button(
            parent, text=text, command=command, font=("Arial", 10, "bold"),
            bg=color, fg="white", relief="flat", padx=10, pady=8
        )
        button.pack(side="left", padx=5)
        return button

    def reset_game(self, new_network):
        if new_network or self.net is None:
            self.net, self.max_blocks = generate_for_level(self.level_var.get())
        self.state = (self.net.start, frozenset(), HACKER)
        self.result = None            # None | "hacker" | "defender" | "timeout"
        self.last_stats = {"visited": 0, "pruned": 0}
        self.last_value = None
        self.history = []             # list of (player, action)
        self.trail = [self.net.start]  # nodes the hacker has visited, in order
        self.last_block = None
        self.hint_node = None

    def new_game(self):
        self.stop_auto()
        self.reset_game(new_network=True)
        self.log.delete(0, "end")
        self.draw()
        self.schedule_next()

    def replay(self):
        self.stop_auto()
        self.reset_game(new_network=False)
        self.log.delete(0, "end")
        self.draw()
        self.schedule_next()

    # ---------------- game flow ----------------
    def human_turn(self):
        """True when it is the human's turn to click a node."""
        if self.result is not None:
            return False
        mode, turn = self.mode_var.get(), self.state[2]
        return (mode == MODE_HACKER and turn == HACKER) or \
               (mode == MODE_DEFENDER and turn == DEFENDER)

    def schedule_next(self):
        """In human modes: let the AI answer (or auto-pass) after a short delay."""
        if self.reply_job is not None:
            self.root.after_cancel(self.reply_job)
            self.reply_job = None
        if self.result is not None or self.mode_var.get() == MODE_AI:
            return
        if self.human_turn():
            if legal_actions(self.net, self.state, self.max_blocks) == [("pass", None)]:
                self.reply_job = self.root.after(AI_REPLY_MS, self.human_pass)
        else:
            self.reply_job = self.root.after(AI_REPLY_MS, self.ai_reply)

    def ai_reply(self):
        self.reply_job = None
        self.next_turn()

    def human_pass(self):
        self.reply_job = None
        if self.human_turn():          # nothing left to block: skip the turn
            self.apply_and_record(("pass", None))

    def next_turn(self):
        if self.result is not None:
            self.stop_auto()
            return
        if self.human_turn():
            self.status.config(text="دورك أنت - اضغط على عقدة في الشبكة")
            return

        action, value, stats = choose_ai_action(
            self.net, self.state, DEFAULT_DEPTH, self.max_blocks
        )
        self.last_stats = stats
        self.last_value = value
        if action is None:            # nobody can move: treat as a Defender win
            self.result = "defender"
            self.stop_auto()
            self.draw()
            return
        self.apply_and_record(action)

    def apply_and_record(self, action):
        player = self.state[2]
        self.state = apply_action(self.state, action)
        self.history.append((player, action))
        self.record(player, action)
        self.hint_node = None

        self.result = game_result(self.net, self.state, len(self.history))
        if self.result is not None:
            self.stop_auto()
        self.draw()
        self.schedule_next()

    def record(self, player, action):
        kind, node = action
        if kind == "move":
            self.trail.append(node)
            text = f"H moves to {node}"
        elif kind == "block":
            self.last_block = node
            text = f"D blocks {node}"
        else:
            text = f"{player} passes"
        self.log.insert("end", f"{len(self.history):>2}. {text}")
        self.log.see("end")

    # ---------------- human player ----------------
    def node_at(self, x, y):
        for node, (nx, ny) in self.net.positions.items():
            if math.hypot(x - nx, y - ny) <= 27:
                return node
        return None

    def action_for(self, node):
        """The action a click on `node` means right now (None if not allowed)."""
        kind = "move" if self.state[2] == HACKER else "block"
        action = (kind, node)
        if action in legal_actions(self.net, self.state, self.max_blocks):
            return action
        return None

    def on_click(self, event):
        if not self.human_turn():
            return
        node = self.node_at(event.x, event.y)
        if node is None:
            return
        action = self.action_for(node)
        if action is None:
            self.status.config(text="حركة غير مسموحة - اختر عقدة مضيئة بالأخضر")
            return
        self.apply_and_record(action)

    def show_hint(self):
        if not self.human_turn():
            self.status.config(
                text="التلميح متاح في دورك فقط (اختر وضع: ألعب كـ Hacker أو Defender)")
            return
        action, value, stats = choose_ai_action(
            self.net, self.state, DEFAULT_DEPTH, self.max_blocks
        )
        self.last_stats = stats
        self.last_value = value
        self.hint_node = action[1] if action and action[0] != "pass" else None
        self.draw()

    # ---------------- auto play ----------------
    def toggle_auto(self):
        if self.mode_var.get() != MODE_AI:
            self.status.config(text="التشغيل التلقائي متاح في وضع AI ضد AI فقط")
            return
        if self.auto_running:
            self.stop_auto()
        elif self.result is None:
            self.auto_running = True
            self.auto_btn.config(text="إيقاف التشغيل التلقائي")
            self.auto_tick()

    def auto_tick(self):
        if not self.auto_running:
            return
        self.next_turn()
        if self.auto_running:
            self.auto_job = self.root.after(AUTO_DELAY_MS, self.auto_tick)

    def stop_auto(self):
        self.auto_running = False
        if self.auto_job is not None:
            self.root.after_cancel(self.auto_job)
            self.auto_job = None
        self.auto_btn.config(text="تشغيل تلقائي")

    # ---------------- rules window ----------------
    def show_rules(self, wait=False):
        win = tk.Toplevel(self.root)
        win.title("قواعد اللعبة")
        win.configure(bg=BG)
        win.geometry("640x580")
        win.transient(self.root)
        tk.Label(win, text="قواعد اللعبة", font=("Arial", 17, "bold"),
                 fg="#e8f1ff", bg=BG).pack(pady=(18, 8))
        tk.Label(win, text=rules_text(), font=("Arial", 11), fg="#dbe7f7", bg=BG,
                 justify="right", anchor="e", wraplength=580
                 ).pack(padx=24, pady=4, fill="x")
        tk.Button(win, text="ابدأ اللعب", command=win.destroy,
                  font=("Arial", 12, "bold"), bg="#168b68", fg="white",
                  relief="flat", padx=24, pady=8).pack(pady=18)
        if wait:                       # block until the player closes the window
            try:
                win.wait_visibility()
                win.grab_set()
            except tk.TclError:
                pass
            self.root.wait_window(win)

    # ---------------- statistics (AI vs AI) ----------------
    def show_stats(self):
        self.stop_auto()
        level = self.level_var.get()
        win = tk.Toplevel(self.root)
        win.title("إحصائيات AI ضد AI")
        win.configure(bg=BG)
        win.geometry("520x230")
        info = tk.Label(win, text="جاري تشغيل الألعاب...", font=("Arial", 11, "bold"),
                        fg="#e8f1ff", bg=BG, justify="center")
        info.pack(pady=(20, 10))
        bars = tk.Canvas(win, width=440, height=34, bg=PANEL, highlightthickness=0)
        bars.pack(pady=6)
        detail = tk.Label(win, text="", font=("Arial", 10), fg="#b9c9df", bg=BG,
                          justify="center")
        detail.pack(pady=6)

        def progress(done, total):
            info.config(text=f"جاري تشغيل الألعاب... {done}/{total}")
            win.update_idletasks()

        try:
            counts, avg_moves = simulate_games(level, STATS_GAMES, progress)
        except tk.TclError:           # the window was closed while running
            return
        total = STATS_GAMES
        h, d, t = counts["hacker"], counts["defender"], counts["timeout"]
        info.config(text=f"{total} لعبة AI ضد AI  |  المستوى: {level}")
        detail.config(
            text=f"Hacker: {h} ({100 * h // total}%)    |    "
                 f"Defender: {d} ({100 * d // total}%)    |    Timeout: {t}\n"
                 f"متوسط عدد الحركات في اللعبة = {avg_moves:.1f}"
        )
        bars.create_rectangle(0, 0, 440 * h / total, 34, fill="#f5a623", width=0)
        bars.create_rectangle(440 * h / total, 0, 440, 34, fill="#4a86d9", width=0)

    # ---------------- drawing ----------------
    def draw(self):
        net = self.net
        self.canvas.delete("all")
        pos, blocked, turn = self.state
        trail_edges = {frozenset(pair) for pair in zip(self.trail, self.trail[1:])}
        human = self.human_turn()
        playable = set()
        if human:
            playable = {a[1] for a in legal_actions(net, self.state, self.max_blocks)
                        if a[1] is not None}

        # Edges
        for a, b in net.edges:
            x1, y1 = net.positions[a]
            x2, y2 = net.positions[b]
            if frozenset((a, b)) in trail_edges:
                self.canvas.create_line(x1, y1, x2, y2, fill="#f5a623", width=5)
            elif a in blocked or b in blocked:
                self.canvas.create_line(x1, y1, x2, y2, fill="#303b4c",
                                        width=2, dash=(4, 4))
            else:
                self.canvas.create_line(x1, y1, x2, y2, fill="#52647e", width=3)

        # Nodes
        for node, (x, y) in net.positions.items():
            if node == pos:
                fill, outline = "#f5a623", "#ffe0a3"      # Hacker
            elif node == net.target:
                fill, outline = "#168b68", "#9af0d2"      # Server
            elif node in blocked:
                fill, outline = "#a83245", "#ff9aaa"      # Blocked
            else:
                fill, outline = "#29415f", "#91b6e3"      # Normal

            width = 2
            if node == self.last_block:
                outline, width = "#ffffff", 4
            r = 25 if node in (net.start, net.target) else 22
            if node in playable:                          # clickable right now
                self.canvas.create_oval(x - r - 6, y - r - 6, x + r + 6, y + r + 6,
                                        outline="#7ee0a1", width=2, dash=(3, 3))
            if node == self.hint_node:                    # the AI's suggestion
                self.canvas.create_oval(x - r - 9, y - r - 9, x + r + 9, y + r + 9,
                                        outline="#4dd0ff", width=4)
            self.canvas.create_oval(x - r, y - r, x + r, y + r,
                                    fill=fill, outline=outline, width=width)
            label = "H" if node == pos else ("SERVER" if node == net.target else node)
            self.canvas.create_text(x, y, text=label, fill="white",
                                    font=("Arial", 9, "bold"))

        self.draw_legend()

        if self.result == "hacker":
            msg = "انتهت اللعبة: Hacker وصل إلى السيرفر الافتراضي!"
        elif self.result == "defender":
            msg = "انتهت اللعبة: Defender منع الوصول إلى السيرفر!"
        elif self.result == "timeout":
            msg = "انتهت اللعبة: تجاوز الحد الأقصى للأدوار - فاز Defender"
        elif human and turn == HACKER:
            msg = "دورك (Hacker): اضغط على عقدة مضيئة مجاورة لتتحرك إليها"
        elif human:
            msg = "دورك (Defender): اضغط على العقدة اللي عايز تحظرها"
        else:
            msg = "الدور الحالي: " + ("Hacker Agent" if turn == HACKER else "Defender Agent")
        self.status.config(text=msg)

        limit = "" if self.max_blocks is None else f"/{self.max_blocks}"
        self.metrics.config(
            text=f"Network #{net.seed}    |    Nodes = {len(net.graph)}    |    "
                 f"Links = {len(net.edges)}    |    Level = {self.level_var.get()}\n"
                 f"Nodes visited = {self.last_stats['visited']}    |    "
                 f"Blocked = {len(blocked)}{limit}    |    "
                 f"Minimax value = {describe_value(self.last_value)}"
        )

    def draw_legend(self):
        items = [("#f5a623", "Hacker"), ("#168b68", "Server"),
                 ("#a83245", "Blocked"), ("#29415f", "Normal")]
        x = 20
        for color, name in items:
            self.canvas.create_oval(x, 436, x + 14, 450, fill=color, outline="")
            self.canvas.create_text(x + 20, 443, text=name, anchor="w",
                                    fill="#b9c9df", font=("Arial", 9))
            x += 100


if __name__ == "__main__":
    root = tk.Tk()
    app = CyberBattleApp(root)
    root.mainloop()