#main code (339-379)
#all lines minimax except \|/
#(361-364)alpha-beta for hacker 
#(375-378)alpha-bata for defender
#Rakezo Bellah
def minimax(net, state, depth, alpha, beta, stats, max_blocks=None, use_pruning=True):
    stats["visited"] += 1

    terminal = terminal_value(net, state, depth)
    if terminal is not None:
        return terminal, None
    if depth == 0:
        return evaluate(net, state), None

    actions = ordered_actions(net, state, max_blocks)
    if not actions:
        return evaluate(net, state), None

    if state[2] == HACKER:               # Hacker maximizes
        best_value, best_action = -math.inf, None
        for action in actions:
            child = apply_action(state, action)
            value, _ = minimax(net, child, depth - 1, alpha, beta, stats,
                               max_blocks, use_pruning)
            if value > best_value:
                best_value, best_action = value, action
            alpha = max(alpha, best_value)            # ← Alpha-Beta
            if use_pruning and beta <= alpha:         # ← Alpha-Beta
                stats["pruned"] += 1                  # ← Alpha-Beta
                break                                 # ← Alpha-Beta
        return best_value, best_action

    # Defender minimizes
    best_value, best_action = math.inf, None
    for action in actions:
        child = apply_action(state, action)
        value, _ = minimax(net, child, depth - 1, alpha, beta, stats,
                           max_blocks, use_pruning)
        if value < best_value:
            best_value, best_action = value, action
        beta = min(beta, best_value)                  # ← Alpha-Beta
        if use_pruning and beta <= alpha:             # ← Alpha-Beta
            stats["pruned"] += 1                      # ← Alpha-Beta
            break                                     # ← Alpha-Beta
    return best_value, best_action
