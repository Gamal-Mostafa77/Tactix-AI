#main code (130-152)
def count_routes(self, start, blocked, limit=ROUTE_CAP):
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
