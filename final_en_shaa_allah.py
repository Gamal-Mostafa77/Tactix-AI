"""
Cyber Battle - Educational Network Simulation (random-network version)

A closed, turn-based graph game. It does NOT connect to or attack real networks.

  Hacker   : moves one step per turn along the virtual network (Start -> Server)
  Defender : blocks one node per turn (never Start, Server or the hacker's node)

Every new game builds a NEW random network (different shape, different number
of nodes). Both agents are played by Minimax + Alpha-Beta pruning.

Run: python cyber_battle_pro.py
"""

# ADDED 2026-12-06 (Cyber Defense Simulator): أسماء أجهزة حقيقية + مستوى خطورة،
# سيناريو "شبكة بنك" و"محطة كهرباء"، مستويات صعوبة، تقرير حادثة مربوط بـ MITRE
# ATT&CK، وتحليل إحصائي (نسب فوز + مقارنة Alpha-Beta). كل ده فوق اللوجيك الأصلي
# من غير ما نغيّر الـ Minimax ولا قواعد اللعبة.
# ADDED 2026-12-01 (human play only — the game logic in sections 1-3 is
# untouched): play as Hacker / play as Defender (mode radio buttons +
# click on the board) and one hint per game (Hint button). The AI answers
# a human move automatically after a short delay.

# =====================================================================
# نسخة للمذاكرة — الكود فيه كومنتات بالعربي بتشرح خوارزميات مادة الـ AI:
#   1) BFS — أقصر مسافة
#   2) DFS — عدّ كل مسارات الهجوم (نقاط الاختناق)
#   3) Minimax + Alpha-Beta — بيلعب اللعبة لحد النهاية (من غير دالة تقييم)
#
# ✅ التعديل الأخير (2026-12-11):
#   - اللعبة ليها نهاية دايماً: يا الـ Hacker يوصل للسيرفر، يا الـ Defender
#     يمنعه. اتشال الحد الأقصى للأدوار (timeout) ونتيجة "انتهت بالوقت".
#   - اتشال "عمق البحث" بالكامل: الـ Minimax دلوقتي بيبحث لحد نهاية اللعبة
#     (فوز أو خسارة) لأن اللعبة دايماً بتخلص.
#   - اتشالت دالة evaluate (التقييم التقريبي): مفيش حاجة اسمها "تخمين"
#     دلوقتي، كل حالة قيمتها فوز أو خسارة حقيقية.
#   - الصعوبة (سهل / متوسط / صعب) بقت في شكل الشبكة نفسها: كل ما الصعوبة
#     تزيد، عدد الأجهزة (النقط) والطبقات بيزيد. الـ AI دايماً بيلعب مثالي.
# =====================================================================

import math
import random
import tkinter as tk
from collections import deque, namedtuple
from tkinter import filedialog, ttk

# =====================================================================
# 1) Constants
# =====================================================================
START, TARGET = "Start", "Server"
HACKER, DEFENDER = "H", "D"

WIN_SCORE = 10_000        # base score of a finished (won / lost) position
UNLIMITED = "غير محدود"   # GUI label for "no block limit"

# --- random network settings (change them to make games easier / harder) ---
# الصعوبة = حجم الشبكة: (أقل، أكتر) عدد أجهزة بين Start و Server.
LEVELS = {"سهل": (6, 7), "متوسط": (8, 10), "صعب": (10, 12)}
DEFAULT_LEVEL = "متوسط"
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
        self.memo = {}               # Minimax cache: (budget, state) -> exact value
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

    # =================================================================
    # خوارزمية مادة الـ AI رقم 1: BFS — البحث بالعرض
    # -----------------------------------------------------------------
    # الفكرة: ابدأ من نقطة البداية، وجرّب كل الجيران الأول (طبقة طبقة)
    #          قبل ما تنزل أعمق. أول مرة توصل للهدف يبقى ده أقصر طريق.
    # هنا: بنحسب أقصر مسافة من مكان الـ Hacker للسيرفر، ولو مفيش طريق
    #      خالص بنرجع ما لا نهاية (math.inf) — وده معناه إن الـ Defender
    #      قفل الطريق وكسب.
    # التعقيد: الزمن والذاكرة O(V + E) — (V = عدد العقد، E = عدد الروابط).
    #          والـ cache اللي تحت بيخلي نفس السؤال ميتكررش.
    # النسخة المنفصلة للمذاكرة: cyber-battle-algorithms/01_bfs_shortest_distance.py
    # =================================================================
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


def _build_random_network(rng, seed, level=DEFAULT_LEVEL):
    """One attempt at building a layered random network (may be rejected)."""
    n_inner = rng.randint(*LEVELS[level])

    # How many layers fit this many nodes (2..MAX_PER_LAYER nodes per layer)?
    # With fewer than MIN_LAYERS the hacker is almost impossible to stop.
    options = [k for k in (3, 4, 5) if 2 * k <= n_inner <= MAX_PER_LAYER * k]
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


def generate_network(seed=None, max_blocks=None, level=DEFAULT_LEVEL):
    """
    Return a brand-new random network (same seed -> same network).

    FAIR networks only: the Defender must have a winning strategy against a
    perfect Hacker (checked with the full Minimax search). Otherwise some networks are
    simply lost for the Defender whatever it does. If the block limit is too
    small for that to be possible (1 block), the fairness check is skipped.
    """
    if seed is None:
        seed = random.randrange(100_000)
    need_fair = max_blocks is None or max_blocks >= 2
    fallback = None
    for attempt in range(300):
        rng = random.Random(seed * 1000 + attempt)
        net = _build_random_network(rng, seed, level)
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


def plies_so_far(state):
    """عدد الحركات اللي اتلعبت لحد الحالة دي (كل بلوك = حركتين: H ثم D)."""
    _, blocked, turn = state
    return 2 * len(blocked) + (1 if turn == DEFENDER else 0)


def defender_out_of_blocks(state, max_blocks):
    """True لو ميزانية العزل خلصت — الـ Defender مبقاش يقدر يحظر تاني."""
    return max_blocks is not None and len(state[1]) >= max_blocks


# =====================================================================
# نهاية اللعبة (Terminal Test) — بدل دالة التقييم
# ---------------------------------------------------------------------
# اللعبة دايماً بتخلص بواحدة من اتنين بس:
#   1) الـ Hacker وصل للسيرفر            -> فوز الـ Hacker  (+)
#   2) مفيش أي طريق مفتوح للسيرفر        -> فوز الـ Defender (-)
# وكمان: لو ميزانية العزل خلصت ولسه فيه طريق، الـ Hacker هيوصل حتماً
# (محدش هيقفله حاجة) فنحسبها فوز له من دلوقتي.
# القيمة = ±(WIN_SCORE - عدد الحركات) عشان الفوز السريع يبقى أحسن،
# والخسارة البطيئة تبقى أحسن من السريعة.
# =====================================================================
def terminal_value(net, state, max_blocks=None):
    """Score of a finished game (or a decided one), or None if it goes on."""
    pos, blocked, turn = state
    ply = plies_so_far(state)
    if pos == net.target:
        return WIN_SCORE - ply                       # Hacker wins
    dist = net.shortest_distance(pos, blocked)
    if dist == math.inf:
        return -(WIN_SCORE - ply)                    # Defender wins
    if defender_out_of_blocks(state, max_blocks):    # nobody can stop him now
        extra = 2 * dist - 1 if turn == HACKER else 2 * dist
        return WIN_SCORE - ply - extra
    return None


# ترتيب الحركات: الـ Defender يجرّب الأول الحظر اللي يبعد الـ Hacker أكتر،
# عشان الـ Alpha-Beta يقصّ بدري — نفس النتيجة، شغل أقل.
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


# =====================================================================
# خوارزمية مادة الـ AI رقم 3: Minimax + Alpha-Beta Pruning
# ---------------------------------------------------------------------
# الفكرة: الـ Minimax بيجرّب كل الحركات لحد نهاية اللعبة وبيفترض إن كل
#          لاعب هيلعب أحسن حركة ليه: الـ Hacker بيعظّم الرقم (Max)،
#          والـ Defender بيقلّله (Min). ومفيش "عمق" ولا "تقييم": كل فرع
#          بينتهي بفوز حقيقي لحد، لأن كل حركة Defender بتحظر جهاز جديد،
#          فاللعبة مش ممكن تفضل شغالة للأبد.
#          والـ Alpha-Beta بيقصّ الفروع اللي مستحيل تغيّر القرار.
#          alpha = أحسن قيمة ضمنها MAX، و beta = أحسن قيمة ضمنها MIN،
#          ولو alpha >= beta يبقى باقي الفرع ده ملوش لازمة — قصّه.
#          و net.memo بتحفظ قيمة كل حالة اتحسبت قبل كده (نفس الحالة
#          ممكن توصلها من أكتر من ترتيب حركات) عشان متتحسبش تاني.
# التعقيد: الزمن O(b^m) من غير قصّ، و O(b^(m/2)) في أحسن حالة مع القصّ.
#          (b = عدد الحركات، m = طول اللعبة)
# =====================================================================
def minimax(net, state, alpha, beta, stats, max_blocks=None,
            use_pruning=True, root=False):
    """Full-game Minimax with optional alpha-beta pruning -> (value, best_action)."""
    stats["visited"] += 1

    if not root:
        terminal = terminal_value(net, state, max_blocks)
        if terminal is not None:
            return terminal, None
        known = net.memo.get((max_blocks, state))
        if known is not None:
            flag, k_value, k_action = known
            if flag == "exact":
                return k_value, k_action
            if flag == "lower":                  # real value >= k_value
                alpha = max(alpha, k_value)
            else:                                # real value <= k_value
                beta = min(beta, k_value)
            if use_pruning and alpha >= beta:
                return k_value, k_action

    actions = ordered_actions(net, state, max_blocks)
    if not actions:                      # Hacker boxed in -> Defender wins
        return -(WIN_SCORE - plies_so_far(state)), None

    start_alpha, start_beta = alpha, beta
    if state[2] == HACKER:               # Hacker maximizes the score
        best_value, best_action = -math.inf, None
        for action in actions:
            child = apply_action(state, action)
            value, _ = minimax(net, child, alpha, beta, stats,
                               max_blocks, use_pruning)
            if value > best_value:
                best_value, best_action = value, action
            if use_pruning:
                alpha = max(alpha, best_value)
            if use_pruning and beta <= alpha:
                stats["pruned"] += 1
                break
    else:                                # Defender minimizes the score
        best_value, best_action = math.inf, None
        for action in actions:
            child = apply_action(state, action)
            value, _ = minimax(net, child, alpha, beta, stats,
                               max_blocks, use_pruning)
            if value < best_value:
                best_value, best_action = value, action
            if use_pruning:
                beta = min(beta, best_value)
            if use_pruning and beta <= alpha:
                stats["pruned"] += 1
                break

    # بنحفظ القيمة: دقيقة لو جوه نطاق alpha-beta، وإلا حد أدنى/أقصى بس.
    if best_value <= start_alpha:
        flag = "upper"
    elif best_value >= start_beta:
        flag = "lower"
    else:
        flag = "exact"
    net.memo[(max_blocks, state)] = (flag, best_value, best_action)
    return best_value, best_action


# دي اللي بتنادي الـ Minimax وبتختار أحسن حركة — وبترجع معاها إحصائيات
# (كام عقدة اتفتحت، وكام فرع اتقصّ) عشان تظهر في الواجهة.
# (الـ AI دايماً بيلعب أحسن حركة — الصعوبة في حجم الشبكة مش في غلط الـ AI.)
def choose_ai_action(net, state, max_blocks=None, use_pruning=True):
    """Run the search for whoever's turn it is. Returns (action, value, stats)."""
    stats = {"visited": 0, "pruned": 0}
    value, action = minimax(net, state, -math.inf, math.inf, stats,
                            max_blocks, use_pruning, root=True)
    return action, value, stats


# بتسأل: هل الـ Defender يقدر يكسب من بداية اللعبة لو لعب صح؟
# (القيمة السالبة معناها إن الـ Defender كسبان لو الاتنين لعبوا صح)
def defender_can_win(net, max_blocks=None):
    stats = {"visited": 0, "pruned": 0}
    value, _ = minimax(net, (net.start, frozenset(), HACKER),
                       -math.inf, math.inf, stats, max_blocks)
    return value < 0


def describe_value(value, state=None):
    """Human-readable meaning of a minimax value (moves counted from `state`)."""
    if value is None or value in (math.inf, -math.inf):
        return "-"
    moves = WIN_SCORE - abs(value) - (plies_so_far(state) if state else 0)
    who = "Hacker" if value > 0 else "Defender"
    return f"فوز مضمون للـ {who} خلال {moves} حركة"


# =====================================================================
# 3b) الطبقة السيبرانية (جديد) — أسماء الأجهزة + مستوى الخطورة +
#     MITRE ATT&CK + تقرير الحادثة + المحاكاة الإحصائية.
#     ⚠ ده عرض وتحليل بس: قواعد اللعبة والـ Minimax ما اتغيّروش خالص.
#     (الدوال اللي تحت بتنادي على نفس دوال القسم 3 من غير ما تعدّلها.)
# =====================================================================
Device = namedtuple("Device", "label kind name risk")

RISK_COLORS = {"Critical": "#ff4d4d", "High": "#ff9f1a", "Medium": "#f4d03f"}
# الخطورة بالعربي (الترتيب من الأخطر للأقل): حرجة > عالية > متوسطة
RISK_AR = {"Critical": "حرجة", "High": "عالية", "Medium": "متوسطة"}


def risk_ar(risk):
    return RISK_AR.get(risk, risk)

# أجهزة الشبكات العشوائية: (الاختصار، النوع، الاسم الكامل، الخطورة).
# edge = قريب من الإنترنت، mid = في النص، deep = قريب من الهدف.
DEVICE_POOLS = {
    "edge": [("FW", "fw", "Firewall", "High"),
             ("VPN", "vpn", "VPN Gateway", "High"),
             ("MAIL", "mail", "Mail Gateway", "Medium"),
             ("LB", "lb", "Load Balancer", "Medium")],
    "mid":  [("WEB", "web", "Web Server", "Medium"),
             ("APP", "app", "Application Server", "High"),
             ("AUTH", "auth", "Active Directory", "Critical"),
             ("DNS", "dns", "DNS Server", "Medium"),
             ("RTR", "rtr", "Core Router", "High"),
             ("API", "api", "API Gateway", "High")],
    "deep": [("DB", "db", "Database", "Critical"),
             ("BKP", "bkp", "Backup Server", "Critical"),
             ("FILE", "file", "File Server", "High"),
             ("SIEM", "siem", "SIEM / Logs", "High")],
}

# سيناريوهات جاهزة (خرائط ثابتة). layers = الطبقات من الإنترنت للهدف.
# كل جهاز: (الاختصار، النوع، الاسم، الخطورة).
SCENARIOS = {
    "random": {"label": "شبكة عشوائية"},
    "bank": {
        "label": "شبكة بنك",
        "seed": "Bank",
        "layers": [list("ABC"), list("DEF"), list("GHI"), list("JKL")],
        "devices": {
            "A": ("FW", "fw", "Firewall", "High"),
            "B": ("VPN", "vpn", "VPN Gateway", "High"),
            "C": ("MAIL", "mail", "Mail Gateway", "Medium"),
            "D": ("WEB", "web", "Web Server", "Medium"),
            "E": ("API", "api", "API Gateway", "High"),
            "F": ("AUTH", "auth", "Active Directory", "Critical"),
            "G": ("APP", "app", "Banking App Server", "High"),
            "H": ("FILE", "file", "File Server", "High"),
            "I": ("RTR", "rtr", "Core Router", "High"),
            "J": ("DB", "db", "Customer Database", "Critical"),
            "K": ("BKP", "bkp", "Backup Server", "Critical"),
            "L": ("SWIFT", "swift", "SWIFT Gateway", "Critical"),
        },
        "target": ("LEDGER", "target", "Core Ledger (دفتر الحسابات)", "Critical"),
        "edges": "cross",
        "extra_edges": [("D", "E"), ("H", "I")],
    },
    "power": {
        "label": "محطة كهرباء",
        "seed": "Power",
        "layers": [list("AB"), list("CDE"), list("FG")],
        "devices": {
            "A": ("VPN", "vpn", "Vendor VPN", "High"),
            "B": ("MAIL", "mail", "Office Mail", "Medium"),
            "C": ("FW", "fw", "IT/OT Firewall", "High"),
            "D": ("AD", "auth", "Active Directory", "Critical"),
            "E": ("HIST", "hist", "Historian Server", "High"),
            "F": ("SCADA", "scada", "SCADA Server", "Critical"),
            "G": ("HMI", "hmi", "HMI Operator Station", "High"),
        },
        "target": ("PLC", "target", "Substation PLCs (التحكم في المحطة)", "Critical"),
        "edges": [("Start", "A"), ("Start", "B"),
                  ("A", "C"), ("A", "D"), ("B", "D"), ("B", "E"),
                  ("C", "F"), ("D", "F"), ("D", "G"), ("E", "G"),
                  ("F", "Server"), ("G", "Server"), ("C", "D")],
    },
}
SCENARIO_KEYS = ["random", "bank", "power"]
SCENARIO_LABELS = [SCENARIOS[k]["label"] for k in SCENARIO_KEYS]



def device_of(net, node):
    """Device info of a node (falls back to a plain device if none)."""
    devices = getattr(net, "devices", {})
    return devices.get(node) or Device(str(node), "generic", str(node), "Medium")


def _depth_from_start(net):
    """BFS depth of every node from Start (used to place devices by layer)."""
    depth = {net.start: 0}
    queue = deque([net.start])
    while queue:
        node = queue.popleft()
        for nxt in net.graph[node]:
            if nxt not in depth:
                depth[nxt] = depth[node] + 1
                queue.append(nxt)
    return depth


def assign_devices(net):
    """Give every node of a RANDOM network a device role (display only)."""
    rng = random.Random(str(net.seed))        # its own RNG: the network is untouched
    depth = _depth_from_start(net)
    max_d = max((depth.get(n, 1) for n in net.inner), default=1)
    used = {}
    devices = {net.start: Device("NET", "internet", "Internet", "-"),
               net.target: Device("CORE", "target", "Core Server", "Critical")}
    for node in sorted(net.inner, key=lambda n: (depth.get(n, 1), n)):
        ratio = 0 if max_d <= 1 else (depth.get(node, 1) - 1) / (max_d - 1)
        pool = "edge" if ratio < 0.25 else ("deep" if ratio > 0.75 else "mid")
        options = DEVICE_POOLS[pool][:]
        rng.shuffle(options)
        label, kind, name, risk = next((o for o in options if o[0] not in used),
                                       options[0])
        used[label] = used.get(label, 0) + 1
        if used[label] > 1:
            label, name = f"{label}{used[label]}", f"{name} #{used[label]}"
        devices[node] = Device(label, kind, name, risk)
    net.devices = devices


def _cross_links(layers):
    """Pattern used by the bank map: every node links to 2 nodes in the next layer."""
    edges = []
    for upper, lower in zip(layers, layers[1:]):
        for i, u in enumerate(upper):
            edges.append((u, lower[i % len(lower)]))
            edges.append((u, lower[(i + 1) % len(lower)]))
    return edges


def _build_scenario(key):
    """A fixed, hand-designed network (bank / power plant)."""
    spec = SCENARIOS[key]
    layers = spec["layers"]
    columns = len(layers) + 2
    xs = [int(X_MIN + (X_MAX - X_MIN) * i / (columns - 1)) for i in range(columns)]
    mid_y = (Y_MIN + Y_MAX) / 2 + 20
    positions = {START: (xs[0], int(mid_y)), TARGET: (xs[-1], int(mid_y))}
    for i, layer in enumerate(layers):
        for j, node in enumerate(layer):
            positions[node] = (xs[i + 1], int(mid_y + (j - (len(layer) - 1) / 2) * 110))

    edges = [(START, layer0) for layer0 in layers[0]]
    if spec["edges"] == "cross":
        edges += _cross_links(layers)
        edges += [(last, TARGET) for last in layers[-1]]
        edges += spec.get("extra_edges", [])
    else:
        edges = list(spec["edges"])

    graph = {node: set() for node in positions}
    for a, b in edges:
        graph[a].add(b)
        graph[b].add(a)
    net = Network({n: sorted(v) for n, v in graph.items()}, positions, spec["seed"])
    net.title = spec["label"]
    net.devices = {node: Device(*info) for node, info in spec["devices"].items()}
    net.devices[START] = Device("NET", "internet", "Internet", "-")
    net.devices[TARGET] = Device(*spec["target"])
    return net


def make_network(scenario="random", max_blocks=None, level=DEFAULT_LEVEL):
    """The one place the app asks for a network: random or a ready scenario."""
    if scenario in SCENARIOS and scenario != "random":
        return _build_scenario(scenario)
    net = generate_network(max_blocks=max_blocks, level=level)
    net.title = SCENARIOS["random"]["label"]
    assign_devices(net)
    return net


# ---------------------------------------------------------------------
# MITRE ATT&CK: بنربط كل خطوة للـ Hacker بتكتيك وتقنية حقيقية.
# (ده تبسيط تعليمي: بنخمّن التقنية من نوع الجهاز اللي دخله.)
# ---------------------------------------------------------------------
COLLECT_KINDS = {"db", "bkp", "file", "hist"}
DISCOVERY_KINDS = {"dns", "rtr", "lb", "siem"}


def attack_step_info(net, prev, node):
    """(tactic, technique, id) for one Hacker move prev -> node."""
    kind = device_of(net, node).kind
    if prev == net.start:
        if kind == "mail":
            return ("Initial Access", "Phishing", "T1566")
        if kind == "vpn":
            return ("Initial Access", "Valid Accounts", "T1078")
        return ("Initial Access", "Exploit Public-Facing Application", "T1190")
    if node == net.target:
        return ("Impact", "Data Manipulation", "T1565")
    if kind == "auth":
        return ("Credential Access", "Brute Force", "T1110")
    if kind in COLLECT_KINDS:
        return ("Collection", "Data from Information Repositories", "T1213")
    if kind in DISCOVERY_KINDS:
        return ("Discovery", "Network Service Discovery", "T1046")
    return ("Lateral Movement", "Remote Services", "T1021")


# ---------------------------------------------------------------------
# تحليل نقاط الاختناق: بنعدّ كل مسارات الهجوم الممكنة (DFS) وبنشوف
# أنهي جهاز بتعدّي عليه أكبر نسبة منها — ده الجهاز اللي يستاهل يتأمّن الأول.
# ---------------------------------------------------------------------
# =====================================================================
# خوارزمية مادة الـ AI رقم 2: DFS — البحث بالعمق
# ---------------------------------------------------------------------
# الفكرة: امشي في أول فرع لآخره قبل ما ترجع وتجرّب الفرع اللي بعده.
# هنا: بنعدّ كل مسارات الهجوم الممكنة من Start للسيرفر، وكل مسار بنزوّد
#      عداد كل جهاز مرّ عليه. الجهاز اللي عدّاده أكبر = نقطة اختناق =
#      أولى بالتأمين.
# التعقيد: O(b^d) في أسوأ حالة — عشان كده فيه cap بيوقف العدّ.
# =====================================================================
def path_exposure(net, cap=200_000):
    """DFS over ALL simple paths Start -> Server. Returns (total, per-node counts, truncated)."""
    counts = {node: 0 for node in net.graph}
    total = 0
    truncated = False

    def dfs(node, path, seen):
        nonlocal total, truncated
        if truncated:
            return
        if node == net.target:
            total += 1
            for n in path:
                counts[n] += 1
            if total >= cap:
                truncated = True
            return
        for nxt in net.graph[node]:
            if nxt not in seen:
                seen.add(nxt)
                path.append(nxt)
                dfs(nxt, path, seen)
                path.pop()
                seen.discard(nxt)

    dfs(net.start, [net.start], {net.start})
    return total, counts, truncated


def min_defense_budget(net):
    """Smallest number of blocks that lets a perfect Defender win (None if impossible)."""
    for budget in range(1, len(net.inner) + 1):
        if defender_can_win(net, budget):
            return budget
    return None


def build_report(net, history, result, max_blocks):
    """The incident report shown after (or during) a game. Returns plain text."""
    lines = []
    add = lines.append
    outcome = {
        "hacker": "الاختراق نجح: الـ Hacker وصل للهدف",
        "defender": "الدفاع نجح: الـ Defender قفل كل الطرق للهدف",
    }.get(result, "اللعبة لسه شغالة (تقرير مؤقت)")
    limit = "غير محدودة" if max_blocks is None else str(max_blocks)

    add("=" * 56)
    add(f"تقرير الحادثة السيبرانية — {getattr(net, 'title', '')} (#{net.seed})")
    add("=" * 56)
    add(f"النتيجة: {outcome}")
    add(f"عدد الحركات: {len(history)}    |    ميزانية العزل: {limit}")

    path = [net.start] + [a[1] for _, a in history if a[0] == "move"]
    blocks = [a[1] for _, a in history if a[0] == "block"]

    add("")
    add("1) مسار الهجوم (مربوط بـ MITRE ATT&CK)")
    if len(path) == 1:
        add("   الـ Hacker لم يتحرك بعد.")
    for i, (prev, node) in enumerate(zip(path, path[1:]), 1):
        tactic, technique, tid = attack_step_info(net, prev, node)
        d = device_of(net, node)
        add(f"   {i}. {device_of(net, prev).label} -> {d.label}  ({d.name} | {risk_ar(d.risk)})")
        add(f"        {tactic}: {technique} [{tid}]")

    add("")
    add("2) الأجهزة اللي اتعزلت (قرارات الـ Defender)")
    if not blocks:
        add("   لا يوجد.")
    for i, node in enumerate(blocks, 1):
        d = device_of(net, node)
        add(f"   {i}. {d.label}  ({d.name})  — خطورة {risk_ar(d.risk)}")

    total, counts, truncated = path_exposure(net)
    ranked = sorted(net.inner, key=lambda n: (-counts[n], n))[:3]
    add("")
    add("3) نقاط الاختناق — الأجهزة اللي بتعدّي عليها أكتر مسارات هجوم")
    add(f"   عدد مسارات الهجوم الممكنة قبل أي دفاع: {total}{'+' if truncated else ''}")
    for i, node in enumerate(ranked, 1):
        d = device_of(net, node)
        pct = 100 * counts[node] / total if total else 0
        add(f"   {i}. {d.label}  ({d.name})  — {pct:.0f}% من المسارات — خطورة {risk_ar(d.risk)}")

    need = min_defense_budget(net)
    add("")
    add("4) الميزانية")
    if need is None:
        add("   الـ Defender ما يقدرش يضمن الفوز على الشبكة دي.")
    else:
        add(f"   أقل ميزانية تضمن فوز الـ Defender: {need} عمليات عزل")

    add("")
    add("5) الخلاصة والتوصية")
    if result == "hacker":
        inner_path = path[1:-1]
        if inner_path:
            top = max(inner_path, key=lambda n: counts[n])
            d = device_of(net, top)
            pct = 100 * counts[top] / total if total else 0
            add(f"   - أخطر نقطة في مسار الاختراق: {d.label} ({d.name}) —")
            add(f"     لو اتأمّنت من الأول كانت هتقفل {pct:.0f}% من مسارات الهجوم.")
        if max_blocks is not None and need is not None and max_blocks < need:
            add(f"   - الميزانية ({max_blocks}) أقل من الحد الأدنى ({need}): مفيش دفاع كان هيضمن الفوز.")
        else:
            add("   - الميزانية كانت كافية نظرياً: الفرق في اختيار الأجهزة المعزولة.")
    elif result == "defender":
        if history and history[-1][0] == DEFENDER and history[-1][1][0] == "block":
            d = device_of(net, history[-1][1][1])
            add(f"   - عزل {d.label} ({d.name}) هو اللي قفل آخر طريق للهدف.")
        elif result == "defender":
            add("   - الـ Hacker اتحاصر في عقدة من غير مخرج.")
        critical = [device_of(net, n).label for n in blocks if device_of(net, n).risk == "Critical"]
        if critical:
            add(f"   - الـ Defender حمى أجهزة حرجة: {', '.join(critical)}.")
    else:
        add("   - كمّل اللعبة لحد النهاية عشان يطلع تحليل كامل.")
    names = ", ".join(device_of(net, n).label for n in ranked)
    add(f"   - توصية: أمّن الأول {names} لأنها بتغطي أكبر نسبة من مسارات الهجوم.")
    add("")
    add("(محاكاة تعليمية مغلقة — مفيش أي اتصال بشبكات حقيقية.)")
    return "\n".join(lines)


# ---------------------------------------------------------------------
# المحاكاة الإحصائية: بنشغّل عدد كبير من الألعاب AI ضد AI على شبكات
# عشوائية ونطلّع نسب الفوز + قد إيه الـ Alpha-Beta بيوفّر.
# ---------------------------------------------------------------------
def simulate_game(net, max_blocks, use_pruning=True):
    """Play one full AI-vs-AI game. It always ends: Hacker reaches the server
    or the Defender cuts every route. Returns result, history, nodes visited."""
    state = (net.start, frozenset(), HACKER)
    history, visited = [], 0
    while True:
        pos, blocked, _ = state
        if pos == net.target or net.shortest_distance(pos, blocked) == math.inf:
            break
        action, _, stats = choose_ai_action(net, state, max_blocks,
                                            use_pruning)
        visited += stats["visited"]
        history.append((state[2], action))
        state = apply_action(state, action)
    result = "hacker" if state[0] == net.target else "defender"
    return {"result": result, "history": history, "visited": visited}


def experiment_once(level, max_blocks):
    """One experiment: a new random network, a full game, and a pruning comparison."""
    net = make_network("random", max_blocks, level)
    game = simulate_game(net, max_blocks)
    first = (net.start, frozenset(), HACKER)
    net.memo.clear()                          # same starting point for both runs
    _, _, with_pruning = choose_ai_action(net, first, max_blocks, True)
    net.memo.clear()
    _, _, without_pruning = choose_ai_action(net, first, max_blocks, False)
    blocked_names = [device_of(net, a[1]).name for _, a in game["history"]
                     if a[0] == "block"]
    return {"result": game["result"], "plies": len(game["history"]),
            "visited_pruned": with_pruning["visited"],
            "visited_full": without_pruning["visited"],
            "blocked": blocked_names}


def summarize_experiments(results):
    """Turn a list of experiment_once() results into the numbers shown in charts."""
    n = len(results) or 1
    count = lambda r: sum(1 for x in results if x["result"] == r)
    pruned = sum(x["visited_pruned"] for x in results) / n
    full = sum(x["visited_full"] for x in results) / n
    block_count = {}
    for x in results:
        for name in x["blocked"]:
            block_count[name] = block_count.get(name, 0) + 1
    return {
        "n": len(results),
        "hacker_pct": 100 * count("hacker") / n,
        "defender_pct": 100 * count("defender") / n,
        "avg_plies": sum(x["plies"] for x in results) / n,
        "avg_pruned": pruned,
        "avg_full": full,
        "saving_pct": 100 * (1 - pruned / full) if full else 0,
        "top_blocks": sorted(block_count.items(), key=lambda kv: -kv[1])[:5],
    }


def draw_bars(canvas, x, y, width, title, rows, fmt=lambda v: f"{v:.0f}"):
    """Tiny horizontal bar chart on a Canvas. rows = [(label, value, color)]."""
    canvas.create_text(x, y, text=title, anchor="w", fill="#e8f1ff",
                       font=("Arial", 11, "bold"))
    top = max((v for _, v, _ in rows), default=0) or 1
    bar_x, bar_w = x + 170, width - 170 - 80
    for i, (label, value, color) in enumerate(rows):
        yy = y + 28 + i * 26
        canvas.create_text(x, yy, text=label, anchor="w", fill="#dbe7f7",
                           font=("Arial", 10))
        w = max(2, bar_w * value / top)
        canvas.create_rectangle(bar_x, yy - 9, bar_x + w, yy + 9, fill=color, outline="")
        canvas.create_text(bar_x + w + 8, yy, text=fmt(value), anchor="w",
                           fill="#ffffff", font=("Arial", 10, "bold"))
    return y + 28 + len(rows) * 26 + 22


# =====================================================================
# 4) Graphical interface
# =====================================================================
BG = "#101827"
PANEL = "#172338"
AUTO_DELAY_MS = 800
HOVER_HINT = "حرّك الماوس فوق أي جهاز لعرض اسمه ومستوى خطورته"
AI_REPLY_MS = 500              # delay before the AI answers a human move
MODE_AI, MODE_HACKER, MODE_DEFENDER = "ai", "hacker", "defender"
MODES = [("AI ضد AI", MODE_AI), ("ألعب كـ Hacker", MODE_HACKER),
         ("ألعب كـ Defender", MODE_DEFENDER)]


class CyberBattleApp:
    def __init__(self, root):
        self.root = root
        self.root.title("Cyber Defense Simulator - AI Network Security")
        self.root.geometry("1030x830")
        self.root.configure(bg=BG)

        self.blocks_var = tk.StringVar(value=UNLIMITED)
        self.pruning_var = tk.BooleanVar(value=True)
        self.mode_var = tk.StringVar(value=MODE_AI)
        self.scenario_var = tk.StringVar(value=SCENARIO_LABELS[0])
        self.difficulty_var = tk.StringVar(value=DEFAULT_LEVEL)
        self.sim_var = tk.StringVar(value="50")
        self.report_win = None
        self.auto_running = False
        self.auto_job = None
        self.reply_job = None
        self.net = None

        self.reset_game(new_network=True)
        self.build_widgets()
        self.draw()
        self.schedule_next()
        self.show_intro()

    # ---------------- intro screen ----------------
    def show_intro(self):
        """Opening screen: the project idea in a few lines."""
        frame = tk.Frame(self.root, bg=BG)
        frame.place(x=0, y=0, relwidth=1, relheight=1)
        tk.Label(frame, text="CYBER DEFENSE SIMULATOR", font=("Arial", 28, "bold"),
                 fg="#e8f1ff", bg=BG).pack(pady=(120, 6))
        tk.Label(frame, text="محاكي دفاع سيبراني بالذكاء الاصطناعي",
                 font=("Arial", 16), fg="#7ee0a1", bg=BG).pack()
        story = ("في شبكة بنك، الـ Hacker بيدخل من الإنترنت وعايز يوصل لدفتر الحسابات. "
                 "مسؤول الأمن (Defender) بيعزل جهاز كل دور بميزانية محدودة. "
                 "الاتنين بيفكروا بـ Minimax + Alpha-Beta لحد آخر اللعبة، "
                 "واللعبة دايماً بتخلص: يا الـ Hacker يوصل، يا الـ Defender يقفل كل الطرق. "
                 "وبعدها بيطلع تقرير حادثة مربوط بإطار MITRE ATT&CK "
                 "بيوضّح أنهي أجهزة كان لازم تتأمّن الأول.")
        tk.Label(frame, text=story, font=("Arial", 12), fg="#b9c9df", bg=BG,
                 justify="center", wraplength=700).pack(pady=26)
        tk.Label(frame, text="BFS  •  DFS  •  Minimax  •  Alpha-Beta  •  Game Theory",
                 font=("Consolas", 10), fg="#6f86a6", bg=BG).pack()
        tk.Label(frame, text="محاكاة تعليمية مغلقة بالكامل — لا تتصل بأي شبكة حقيقية",
                 font=("Arial", 10), fg="#6f86a6", bg=BG).pack(pady=(6, 24))
        tk.Button(frame, text="ابدأ المحاكاة", command=frame.destroy,
                  font=("Arial", 13, "bold"), bg="#168b68", fg="white",
                  relief="flat", padx=26, pady=10).pack()

    # ---------------- setup ----------------
    def build_widgets(self):
        tk.Label(
            self.root, text="CYBER DEFENSE SIMULATOR  |  Hacker vs Defender",
            font=("Arial", 17, "bold"), fg="#e8f1ff", bg=BG
        ).pack(pady=(8, 2))

        body = tk.Frame(self.root, bg=BG)
        body.pack(pady=6)

        self.canvas = tk.Canvas(
            body, width=CANVAS_W, height=CANVAS_H, bg=PANEL, highlightthickness=0
        )
        self.canvas.pack(side="left", padx=(10, 8))
        self.canvas.bind("<Button-1>", self.on_click)
        self.canvas.bind("<Motion>", self.on_motion)

        side = tk.Frame(body, bg=BG)
        side.pack(side="left", fill="y", padx=(0, 10))
        tk.Label(side, text="سجل الحركات", font=("Arial", 11, "bold"),
                 fg="#e8f1ff", bg=BG).pack(pady=(0, 4))
        self.log = tk.Listbox(
            side, width=24, height=22, bg=PANEL, fg="#dbe7f7",
            font=("Consolas", 10), relief="flat", highlightthickness=0,
            activestyle="none"
        )
        self.log.pack(fill="y", expand=True)

        self.info = tk.Label(
            self.root, text=HOVER_HINT, font=("Arial", 10), fg="#7ee0a1", bg=BG
        )
        self.info.pack(pady=(2, 0))
        self.status = tk.Label(
            self.root, text="", font=("Arial", 12, "bold"), fg="#ffffff", bg=BG
        )
        self.status.pack(pady=(4, 2))
        self.metrics = tk.Label(
            self.root, text="", font=("Arial", 10), fg="#b9c9df", bg=BG,
            justify="center"
        )
        self.metrics.pack(pady=2)

        # --- options ---
        options = tk.Frame(self.root, bg=BG)
        options.pack(pady=(8, 2))
        tk.Label(options, text="ميزانية العزل (أقصى عدد حظر):", fg="#e8f1ff",
                 bg=BG).pack(side="left", padx=4)
        ttk.Combobox(options, values=[UNLIMITED, "1", "2", "3", "4"], width=10,
                     state="readonly", textvariable=self.blocks_var
                     ).pack(side="left", padx=(0, 14))
        tk.Checkbutton(
            options, text="Alpha-Beta Pruning", variable=self.pruning_var,
            fg="#e8f1ff", bg=BG, selectcolor="#29415f",
            activebackground=BG, activeforeground="#ffffff"
        ).pack(side="left", padx=4)

        # --- scenario / difficulty / simulation ---
        cyber = tk.Frame(self.root, bg=BG)
        cyber.pack(pady=(4, 2))
        tk.Label(cyber, text="السيناريو:", fg="#e8f1ff", bg=BG).pack(side="left", padx=4)
        scenario_box = ttk.Combobox(cyber, values=SCENARIO_LABELS, width=12,
                                    state="readonly", textvariable=self.scenario_var)
        scenario_box.pack(side="left", padx=(0, 12))
        scenario_box.bind("<<ComboboxSelected>>", self.on_scenario_change)
        tk.Label(cyber, text="الصعوبة (حجم الشبكة):", fg="#e8f1ff", bg=BG).pack(side="left", padx=4)
        difficulty_box = ttk.Combobox(cyber, values=list(LEVELS), width=8,
                                      state="readonly", textvariable=self.difficulty_var)
        difficulty_box.pack(side="left", padx=(0, 12))
        difficulty_box.bind("<<ComboboxSelected>>", self.on_difficulty_change)
        tk.Label(cyber, text="محاكاة إحصائية (عدد الألعاب):", fg="#e8f1ff",
                 bg=BG).pack(side="left", padx=4)
        ttk.Combobox(cyber, values=["20", "50", "100"], width=5, state="readonly",
                     textvariable=self.sim_var).pack(side="left", padx=(0, 6))
        self.make_button(cyber, "تشغيل المحاكاة", self.run_statistics, "#2474d2")
        self.report_btn = self.make_button(cyber, "تقرير الحادثة", self.show_report, "#a83245")

        # --- who plays ---
        settings = tk.Frame(self.root, bg=BG)
        settings.pack(pady=(2, 2))
        tk.Label(settings, text="مين اللي بيلعب:", fg="#e8f1ff",
                 bg=BG).pack(side="left", padx=4)
        for text, value in MODES:
            tk.Radiobutton(
                settings, text=text, value=value, variable=self.mode_var,
                command=self.replay, fg="#e8f1ff", bg=BG, selectcolor="#29415f",
                activebackground=BG, activeforeground="#ffffff"
            ).pack(side="left", padx=6)

        # --- buttons ---
        controls = tk.Frame(self.root, bg=BG)
        controls.pack(pady=8)
        self.make_button(controls, "الخطوة التالية (AI)", self.next_turn, "#2474d2")
        self.auto_btn = self.make_button(controls, "تشغيل تلقائي",
                                         self.toggle_auto, "#168b68")
        self.hint_btn = self.make_button(controls, "تلميح", self.show_hint, "#c98a12")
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
            self.net = make_network(self.current_scenario(), self.get_max_blocks(),
                                    self.difficulty_var.get())
        self.state = (self.net.start, frozenset(), HACKER)
        self.result = None            # None | "hacker" | "defender"
        self.last_stats = {"visited": 0, "pruned": 0}
        self.last_value_text = "-"
        self.history = []             # list of (player, action)
        self.trail = [self.net.start]  # nodes the hacker has visited, in order
        self.last_block = None
        self.hint_used = False        # one hint for the whole game
        self.hint_node = None

    def new_game(self):
        self.stop_auto()
        self.cancel_reply()
        self.reset_game(new_network=True)
        self.log.delete(0, "end")
        self.draw()
        self.schedule_next()

    def replay(self):
        self.stop_auto()
        self.cancel_reply()
        self.reset_game(new_network=False)
        self.log.delete(0, "end")
        self.draw()
        self.schedule_next()

    # ---------------- options ----------------
    def get_max_blocks(self):
        value = self.blocks_var.get()
        return None if value == UNLIMITED else int(value)

    def current_scenario(self):
        label = self.scenario_var.get()
        return SCENARIO_KEYS[SCENARIO_LABELS.index(label)] if label in SCENARIO_LABELS else "random"

    def on_difficulty_change(self, _event=None):
        """A new level = a new (bigger or smaller) random network."""
        if self.current_scenario() == "random":
            self.new_game()

    def on_scenario_change(self, _event=None):
        """Ready scenarios start with the smallest budget that still lets the Defender win."""
        key = self.current_scenario()
        if key == "random":
            self.blocks_var.set(UNLIMITED)
        else:
            need = min_defense_budget(make_network(key))
            self.blocks_var.set(str(need) if need in (1, 2, 3, 4) else UNLIMITED)
        self.new_game()

    # ---------------- game flow ----------------
    def compute_result(self):
        pos, blocked, _ = self.state
        if pos == self.net.target:
            return "hacker"
        if self.net.shortest_distance(pos, blocked) == math.inf:
            return "defender"
        return None

    def next_turn(self):
        if self.result is not None:
            self.stop_auto()
            return
        if self.human_turn():
            self.status.config(text="دورك أنت - اضغط على عقدة في الشبكة")
            return

        action, value, stats = choose_ai_action(
            self.net, self.state, self.get_max_blocks(),
            self.pruning_var.get()
        )
        self.last_stats = stats
        self.last_value_text = describe_value(value, self.state)
        if action is None:            # nobody can move: treat as a Defender win
            self.result = "defender"
            self.stop_auto()
            self.draw()
            return
        self.apply_and_record(action)

    # ---------------- human player ----------------
    def human_turn(self):
        """True when it is the human's turn to click a node."""
        if self.result is not None or self.walkover():
            return False
        mode, turn = self.mode_var.get(), self.state[2]
        return (mode == MODE_HACKER and turn == HACKER) or \
               (mode == MODE_DEFENDER and turn == DEFENDER)

    def walkover(self):
        """Defender used every block: nothing can stop the Hacker, so he just walks in."""
        return (self.result is None and self.state[2] == HACKER
                and defender_out_of_blocks(self.state, self.get_max_blocks()))

    def cancel_reply(self):
        if self.reply_job is not None:
            try:
                self.root.after_cancel(self.reply_job)
            except tk.TclError:
                pass
            self.reply_job = None

    def schedule_next(self):
        """In human modes: let the AI answer (or auto-pass) after a short delay."""
        self.cancel_reply()
        try:
            if self.result is not None or self.mode_var.get() == MODE_AI:
                return
            if self.human_turn():
                if legal_actions(self.net, self.state, self.get_max_blocks()) == [("pass", None)]:
                    self.reply_job = self.root.after(AI_REPLY_MS, self.human_pass)
            else:
                self.reply_job = self.root.after(AI_REPLY_MS, self.ai_reply)
        except tk.TclError:
            pass

    def ai_reply(self):
        self.reply_job = None
        self.next_turn()

    def human_pass(self):
        self.reply_job = None
        if self.human_turn():          # nothing left to block: skip the turn
            self.apply_and_record(("pass", None))

    def apply_and_record(self, action):
        """Apply one move (AI or human), then redraw and schedule the reply."""
        player = self.state[2]
        self.state = apply_action(self.state, action)
        self.history.append((player, action))
        self.record(player, action)
        self.hint_node = None

        self.result = self.compute_result()
        if self.result is not None:
            self.stop_auto()
        self.draw()
        self.schedule_next()
        if self.result is not None:
            self.root.after(700, self.show_report)      # incident report pops up

    def node_at(self, x, y):
        for node, (nx, ny) in self.net.positions.items():
            if math.hypot(x - nx, y - ny) <= 27:
                return node
        return None

    def action_for(self, node):
        """The action a click on `node` means right now (None if not allowed)."""
        kind = "move" if self.state[2] == HACKER else "block"
        action = (kind, node)
        if action in legal_actions(self.net, self.state, self.get_max_blocks()):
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
        """One hint per game: highlight the AI's suggested move for your side."""
        if not self.human_turn():
            self.status.config(
                text="التلميح متاح في دورك فقط (اختر وضع: ألعب كـ Hacker أو Defender)")
            return
        if self.hint_used:
            self.status.config(text="استخدمت التلميح بتاع اللعبة دي - تلميح واحد بس في اللعبة كلها")
            return
        action, value, stats = choose_ai_action(
            self.net, self.state, self.get_max_blocks(), self.pruning_var.get()
        )
        # A "pass" (or no) suggestion shows nothing, so it must not
        # consume the one hint of the game.
        if action is None or action[0] == "pass":
            self.status.config(text="لا توجد حركة مقترحة - سيتم تمرير الدور تلقائياً")
            return
        self.hint_used = True
        self.last_stats = stats
        self.last_value_text = describe_value(value, self.state)
        self.hint_node = action[1]
        self.draw()

    def on_motion(self, event):
        node = self.node_at(event.x, event.y)
        if node is None:
            text = HOVER_HINT
        else:
            d = device_of(self.net, node)
            text = f"{d.label}  |  {d.name}  |  الخطورة: {risk_ar(d.risk)}"
        if self.info.cget("text") != text:
            self.info.config(text=text)

    # ---------------- incident report ----------------
    def show_report(self):
        if self.report_win is not None:
            try:
                self.report_win.destroy()
            except tk.TclError:
                pass
        text = build_report(self.net, self.history, self.result, self.get_max_blocks())
        win = tk.Toplevel(self.root)
        win.title("تقرير الحادثة السيبرانية")
        win.configure(bg=BG)
        win.geometry("680x640")
        box = tk.Text(win, bg=PANEL, fg="#dbe7f7", font=("Consolas", 10),
                      relief="flat", wrap="word", padx=12, pady=10)
        box.pack(fill="both", expand=True, padx=10, pady=(10, 4))
        box.insert("1.0", text)
        box.config(state="disabled")
        self.make_button(win, "حفظ التقرير (.txt)",
                         lambda: self.save_report(text), "#168b68")
        self.report_win = win

    def save_report(self, text):
        path = filedialog.asksaveasfilename(
            defaultextension=".txt", initialfile="incident_report.txt",
            filetypes=[("Text", "*.txt")])
        if path:
            with open(path, "w", encoding="utf-8") as f:
                f.write(text)

    # ---------------- statistics (many AI-vs-AI games) ----------------
    def run_statistics(self):
        count = int(self.sim_var.get())
        budget, level = self.get_max_blocks(), self.difficulty_var.get()
        win = tk.Toplevel(self.root)
        win.title("المحاكاة الإحصائية")
        win.configure(bg=BG)
        win.geometry("640x600")
        head = tk.Label(win, text=f"جاري تشغيل {count} لعبة...", fg="#e8f1ff",
                        bg=BG, font=("Arial", 12, "bold"))
        head.pack(pady=(40, 10))
        bar = ttk.Progressbar(win, maximum=count, length=480)
        bar.pack(pady=10)
        state = {"job": None, "closed": False}
        results = []

        def on_close():
            state["closed"] = True
            if state["job"] is not None:
                try:
                    self.root.after_cancel(state["job"])
                except tk.TclError:
                    pass
            win.destroy()

        def step():
            if state["closed"]:
                return
            results.append(experiment_once(level, budget))
            bar["value"] = len(results)
            head.config(text=f"تم {len(results)} من {count} لعبة...")
            if len(results) < count:
                state["job"] = self.root.after(1, step)
            else:
                head.destroy()
                bar.destroy()
                self.show_statistics(win, results, level, budget)

        win.protocol("WM_DELETE_WINDOW", on_close)
        state["job"] = self.root.after(50, step)

    def show_statistics(self, win, results, level, budget):
        s = summarize_experiments(results)
        limit = "غير محدودة" if budget is None else str(budget)
        canvas = tk.Canvas(win, width=620, height=580, bg=PANEL, highlightthickness=0)
        canvas.pack(padx=10, pady=10)
        canvas.create_text(20, 22, anchor="w", fill="#ffffff", font=("Arial", 13, "bold"),
                           text=f"نتائج {s['n']} لعبة AI ضد AI  |  الصعوبة: {level}  |  ميزانية {limit}")
        canvas.create_text(20, 46, anchor="w", fill="#9fb3cf", font=("Arial", 9),
                           text="شبكات عشوائية جديدة في كل لعبة  |  متوسط الحركات: "
                                f"{s['avg_plies']:.1f}")
        y = 78
        y = draw_bars(canvas, 20, y, 580, "مين كسب؟ (%)", [
            ("Hacker (اختراق)", s["hacker_pct"], "#f5a623"),
            ("Defender (دفاع)", s["defender_pct"], "#168b68")],
            fmt=lambda v: f"{v:.0f}%")
        y = draw_bars(canvas, 20, y + 6, 580,
                      "عقد البحث في أول حركة (متوسط)", [
            ("بدون Alpha-Beta", s["avg_full"], "#a83245"),
            ("مع Alpha-Beta", s["avg_pruned"], "#2474d2")])
        canvas.create_text(20, y - 6, anchor="w", fill="#7ee0a1", font=("Arial", 11, "bold"),
                           text=f"الـ Alpha-Beta وفّر {s['saving_pct']:.0f}% من البحث بنفس القرار")
        y = draw_bars(canvas, 20, y + 24, 580, "أكتر الأجهزة اتعزلت", [
            (name, count, "#8a4fd3") for name, count in s["top_blocks"]] or
            [("لا يوجد", 0, "#46556b")])

    def record(self, player, action):
        kind, node = action
        label = device_of(self.net, node).label if node is not None else ""
        if kind == "move":
            self.trail.append(node)
            text = f"H -> {label}"
        elif kind == "block":
            self.last_block = node
            text = f"D isolates {label}"
        else:
            text = f"{player} passes"
        self.log.insert("end", f"{len(self.history):>2}. {text}")
        self.log.see("end")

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

    # ---------------- drawing ----------------
    def draw(self):
        net = self.net
        self.canvas.delete("all")
        pos, blocked, turn = self.state
        trail_edges = {frozenset(pair) for pair in zip(self.trail, self.trail[1:])}
        human = self.human_turn()
        playable = set()
        if human:
            playable = {a[1] for a in legal_actions(net, self.state, self.get_max_blocks())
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
            device = device_of(net, node)
            label = "H" if node == pos else device.label
            self.canvas.create_text(x, y, text=label, fill="white",
                                    font=("Arial", 8 if len(label) > 4 else 9, "bold"))
            if device.risk in RISK_COLORS:                # risk badge (top-right)
                bx, by = x + int(r * 0.75), y - int(r * 0.75)
                self.canvas.create_oval(bx - 5, by - 5, bx + 5, by + 5,
                                        fill=RISK_COLORS[device.risk], outline=BG, width=1)

        self.draw_legend()
        report_btn = getattr(self, "report_btn", None)
        if report_btn is not None:
            report_btn.config(state="normal" if self.result is not None else "disabled")
        hint_btn = getattr(self, "hint_btn", None)
        if hint_btn is not None:
            hint_btn.config(
                text="تلميح (اتستخدم)" if self.hint_used else "تلميح (مرة واحدة)")

        if self.result == "hacker":
            msg = "انتهت اللعبة: Hacker وصل إلى السيرفر الافتراضي!"
        elif self.result == "defender":
            msg = "انتهت اللعبة: Defender منع الوصول إلى السيرفر!"
        elif self.walkover():
            msg = "ميزانية العزل خلصت: مفيش حاجة هتوقف الـ Hacker، هيكمّل للسيرفر"
        elif human and turn == HACKER:
            msg = "دورك (Hacker): اضغط على عقدة مضيئة مجاورة لتتحرك إليها"
        elif human:
            msg = "دورك (Defender): اضغط على العقدة اللي عايز تحظرها"
        else:
            msg = "الدور الحالي: " + ("Hacker Agent" if turn == HACKER else "Defender Agent")
        self.status.config(text=msg)

        max_blocks = self.get_max_blocks()
        limit = "∞" if max_blocks is None else str(max_blocks)
        self.metrics.config(
            text=f"{getattr(net, 'title', '')} #{net.seed}    |    Nodes = {len(net.graph)}    |    "
                 f"Links = {len(net.edges)}\n"
                 f"Level = {self.difficulty_var.get()}    |    "
                 f"Nodes visited = {self.last_stats['visited']}    |    "
                 f"Pruning cutoffs = {self.last_stats['pruned']}    |    "
                 f"Blocked = {len(blocked)}/{limit}    |    "
                 f"Minimax value = {self.last_value_text}"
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
        x = 440                                       # risk legend (badge colours)
        for risk, color in RISK_COLORS.items():
            self.canvas.create_oval(x, 438, x + 10, 448, fill=color, outline="")
            self.canvas.create_text(x + 16, 443, text=RISK_AR[risk], anchor="w",
                                    fill="#b9c9df", font=("Arial", 9))
            x += 90


if __name__ == "__main__":
    root = tk.Tk()
    app = CyberBattleApp(root)
    root.mainloop()