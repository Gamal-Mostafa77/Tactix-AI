# main code (300-337)
def terminal_value(net, state, depth_left):
    pos, blocked, _ = state
    if pos == net.target:
        return WIN_SCORE + depth_left            # Hacker wins
    if net.shortest_distance(pos, blocked) == math.inf:
        return -(WIN_SCORE + depth_left)         # Defender wins
    return None

def evaluate(net, state):
    pos, blocked, _ = state
    dist = net.shortest_distance(pos, blocked)
    if dist == math.inf:
        return -WIN_SCORE
    routes = net.count_routes(pos, blocked)
    return -10 * dist + 2 * routes

def ordered_actions(net, state, max_blocks=None):
    actions = legal_actions(net, state, max_blocks)
    def distance_after(action):
        child = apply_action(state, action)
        return net.shortest_distance(child[0], child[1])
    return sorted(actions, key=distance_after, reverse=(state[2] == DEFENDER))
