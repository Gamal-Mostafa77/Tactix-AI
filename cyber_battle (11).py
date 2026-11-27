"""
Cyber Battle - Educational Network Simulation (random-network version)

A closed, turn-based graph game. It does NOT connect to or attack real networks.

  Hacker   : moves one step per turn along the virtual network (Start -> Server)
  Defender : blocks one node per turn (never Start, Server or the hacker's node)

Every new game builds a NEW random network (different shape, different number
of nodes). Both agents are played by Minimax + Alpha-Beta pruning.

Run: python cyber_battle.py
"""

import math
import random
import tkinter as tk
from collections import deque
from tkinter import ttk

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
UNLIMITED = "غير محدود"   # GUI label for "no block limit"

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


def generate_network(seed=None, max_blocks=None):
    """
    Return a brand-new random network (same seed -> same network).

    FAIR networks only: the Defender must have a winning strategy against a
    perfect Hacker (checked with solve_exact). Otherwise some networks are
    simply lost for the Defender whatever it does. If the block limit is too
    small for that to be possible (1 block), the fairness check is skipped.
    """
    if seed is None:
        seed = random.randrange(100_000)
    need_fair = max_blocks is None or max_blocks >= 2
    fallback = None
    for attempt in range(300):
        rng = random.Random(seed * 1000 + attempt)
        net = _build_random_network(rng, seed)
        if net is None:
            continue
        if not need_fair or defender_can_win(net, max_blocks):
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
        self.root.geometry("1010x740")
        self.root.configure(bg=BG)

        self.depth_var = tk.IntVar(value=DEFAULT_DEPTH)
        self.blocks_var = tk.StringVar(value=UNLIMITED)
        self.pruning_var = tk.BooleanVar(value=True)
        self.auto_running = False
        self.auto_job = None
        self.net = None

        self.reset_game(new_network=True)
        self.build_widgets()
        self.draw()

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

        # --- options ---
        options = tk.Frame(self.root, bg=BG)
        options.pack(pady=(8, 2))
        tk.Label(options, text="عمق البحث:", fg="#e8f1ff", bg=BG).pack(side="left", padx=4)
        ttk.Spinbox(options, from_=1, to=MAX_DEPTH, width=4,
                    textvariable=self.depth_var).pack(side="left", padx=(0, 14))
        tk.Label(options, text="أقصى عدد حظر للـ Defender:", fg="#e8f1ff",
                 bg=BG).pack(side="left", padx=4)
        ttk.Combobox(options, values=[UNLIMITED, "1", "2", "3", "4"], width=10,
                     state="readonly", textvariable=self.blocks_var
                     ).pack(side="left", padx=(0, 14))
        tk.Checkbutton(
            options, text="Alpha-Beta Pruning", variable=self.pruning_var,
            fg="#e8f1ff", bg=BG, selectcolor="#29415f",
            activebackground=BG, activeforeground="#ffffff"
        ).pack(side="left", padx=4)

        # --- buttons ---
        controls = tk.Frame(self.root, bg=BG)
        controls.pack(pady=8)
        self.make_button(controls, "الخطوة التالية (AI)", self.next_turn, "#2474d2")
        self.auto_btn = self.make_button(controls, "تشغيل تلقائي",
                                         self.toggle_auto, "#168b68")
        self.make_button(controls, "لعبة جديدة (شبكة جديدة)", self.new_game, "#8a4fd3")
        self.make_button(controls, "إعادة نفس الشبكة", self.replay, "#46556b")

    @staticmethod
    def make_button(parent, text, command, color):
        button = tk.Button(
            parent, text=text, command=command, font=("Arial", 11, "bold"),
            bg=color, fg="white", relief="flat", padx=14, pady=8
        )
        button.pack(side="left", padx=6)
        return button

    def reset_game(self, new_network):
        if new_network or self.net is None:
            self.net = generate_network(max_blocks=self.get_max_blocks())
        self.state = (self.net.start, frozenset(), HACKER)
        self.result = None            # None | "hacker" | "defender" | "timeout"
        self.last_stats = {"visited": 0, "pruned": 0}
        self.last_value = None
        self.history = []             # list of (player, action)
        self.trail = [self.net.start]  # nodes the hacker has visited, in order
        self.last_block = None

    def new_game(self):
        self.stop_auto()
        self.reset_game(new_network=True)
        self.log.delete(0, "end")
        self.draw()

    def replay(self):
        self.stop_auto()
        self.reset_game(new_network=False)
        self.log.delete(0, "end")
        self.draw()

    # ---------------- options ----------------
    def get_depth(self):
        try:
            depth = int(self.depth_var.get())
        except (tk.TclError, ValueError):
            depth = DEFAULT_DEPTH
        return max(1, min(MAX_DEPTH, depth))

    def get_max_blocks(self):
        value = self.blocks_var.get()
        return None if value == UNLIMITED else int(value)

    # ---------------- game flow ----------------
    def compute_result(self):
        pos, blocked, _ = self.state
        if pos == self.net.target:
            return "hacker"
        if self.net.shortest_distance(pos, blocked) == math.inf:
            return "defender"
        if len(self.history) >= MAX_PLIES:
            return "timeout"
        return None

    def next_turn(self):
        if self.result is not None:
            self.stop_auto()
            return

        action, value, stats = choose_ai_action(
            self.net, self.state, self.get_depth(), self.get_max_blocks(),
            self.pruning_var.get()
        )
        self.last_stats = stats
        self.last_value = value
        if action is None:            # nobody can move: treat as a Defender win
            self.result = "defender"
            self.stop_auto()
            self.draw()
            return

        player = self.state[2]
        self.state = apply_action(self.state, action)
        self.history.append((player, action))
        self.record(player, action)

        self.result = self.compute_result()
        if self.result is not None:
            self.stop_auto()
        self.draw()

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

    # ---------------- auto play ----------------
    def toggle_auto(self):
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

    # ---------------- drawing ----------------
    def draw(self):
        net = self.net
        self.canvas.delete("all")
        pos, blocked, turn = self.state
        trail_edges = {frozenset(pair) for pair in zip(self.trail, self.trail[1:])}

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
        else:
            msg = "الدور الحالي: " + ("Hacker Agent" if turn == HACKER else "Defender Agent")
        self.status.config(text=msg)

        max_blocks = self.get_max_blocks()
        limit = "∞" if max_blocks is None else str(max_blocks)
        self.metrics.config(
            text=f"Network #{net.seed}    |    Nodes = {len(net.graph)}    |    "
                 f"Links = {len(net.edges)}\n"
                 f"Depth = {self.get_depth()}    |    "
                 f"Nodes visited = {self.last_stats['visited']}    |    "
                 f"Pruning cutoffs = {self.last_stats['pruned']}    |    "
                 f"Blocked = {len(blocked)}/{limit}    |    "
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