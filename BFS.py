#main code (108-128)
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
