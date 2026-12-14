"""Reference algorithm for 3-colouring a graph of diameter at most two.

Requires Python 3.10+ and no third-party modules. Vertices are numbered
0,...,n-1.  This is an implementation of a polynomial existence proof.
Its worst-case polynomial has a very large degree.

CLI: python d2color.py input.json
File format: {"n": 4, "edges": [[0,1],[1,2],[2,3],[3,0]]}
"""
from __future__ import annotations

import json
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from typing import Iterable, Iterator, Optional
import sys

Pins = tuple[int, int, int]  # vertex sets pinned to colours 0,1,2
EMPTY: Pins = (0, 0, 0)
COLORS = (0, 1, 2)
COLOR_PAIRS = ((0, 1), (0, 2), (1, 2))
Coloring = tuple[int, ...]


def bits(mask: int) -> Iterator[int]:
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def add(p: Pins, x: int, i: int) -> Pins:
    q = list(p)
    q[i] |= 1 << x
    return tuple(q)


def _lists_sat(edges: list[tuple[int, int]],
               domains: list[tuple[int, ...]]) -> Optional[Coloring]:
    """Binary list colouring by iterative Kosaraju. Inactive vertices have (-1,)."""
    n = len(domains)
    if any(not d for d in domains):
        return None
    if any(len(d) > 2 for d in domains):
        raise ValueError("expected at most two values")
    choices = [(d[0], d[-1]) for d in domains]
    adj = [[] for _ in range(2 * n)]
    rev = [[] for _ in range(2 * n)]
    for x, y in edges:
        if choices[x][0] < 0 or choices[y][0] < 0:
            continue
        for i, a in enumerate(choices[x]):
            for j, b in enumerate(choices[y]):
                if a == b:
                    u, v = 2 * x + i, 2 * y + j
                    adj[u].append(v ^ 1)
                    rev[v ^ 1].append(u)
                    adj[v].append(u ^ 1)
                    rev[u ^ 1].append(v)
    order, seen = [], set()
    for v in range(2 * n):
        if v in seen:
            continue
        stack = [v]
        while stack:
            u = stack.pop()
            if u < 0:
                order.append(~u)
            elif u not in seen:
                seen.add(u)
                stack.append(~u)
                stack.extend(adj[u])

    comp = [-1] * (2 * n)
    for k, v in enumerate(reversed(order)):
        if comp[v] >= 0:
            continue
        stack = [v]
        while stack:
            u = stack.pop()
            if comp[u] < 0:
                comp[u] = k
                stack.extend(rev[u])
    if any(comp[2*x] == comp[2*x+1] for x in range(n)):
        return None
    return tuple(d[int(comp[2*x] < comp[2*x+1])] for x, d in enumerate(choices))


class Solver:
    def __init__(self, n: int, edges: Iterable[tuple[int, int]]) -> None:
        if n < 0:
            raise ValueError("negative vertex count")
        self.n = n
        self.all = (1 << n) - 1
        self.nb = [0] * n
        for x, y in edges:
            if not (0 <= x < n and 0 <= y < n and x != y):
                raise ValueError(f"invalid edge {x,y}")
            self.nb[x] |= 1 << y
            self.nb[y] |= 1 << x
        self.edges = [(x, y) for x, ns in enumerate(self.nb) for y in bits(ns) if x < y]
        for x in range(n):
            reach = self.nb[x] | (1 << x)
            for y in bits(self.nb[x]):
                reach |= self.nb[y]
            if reach != self.all:
                raise ValueError("the graph is disconnected or has diameter greater than 2")
        self.stats = Counter()
        # Optional, bounded memoisation. Logical results are independent of eviction.
        self.close = lru_cache(maxsize=60000)(self._close)
        self.look = lru_cache(maxsize=60000)(self._look)
        self.domains = lru_cache(maxsize=5000)(self._domains)
        self.loose = lru_cache(maxsize=60000)(self._loose)

    def _close(self, p: Pins) -> Optional[Pins]:
        """U. Work-list evaluation of the same closure as D2.saturate."""
        a, b, c = p
        if (a & b) | (a & c) | (b & c):
            return None
        fixed = [a, b, c]
        pending = [a, b, c]
        blocked = [0, 0, 0]
        while any(pending):
            for i in COLORS:
                todo = pending[i]
                if not todo:
                    continue
                pending[i] = 0
                for v in bits(todo):
                    blocked[i] |= self.nb[v]
                if fixed[i] & blocked[i]:
                    return None
                # Newly blocked i can force either of the other two colours.
                for j, k in (((i+1) % 3, (i+2) % 3), ((i+2) % 3, (i+1) % 3)):
                    forced = blocked[i] & blocked[j] & ~fixed[k]
                    if forced & (fixed[i] | fixed[j] | blocked[k]):
                        return None
                    fixed[k] |= forced
                    pending[k] |= forced
        return tuple(fixed)

    def _look(self, p: Pins) -> bool:
        """L. One additional question at each vertex, each answered by U."""
        q = self.close(p)
        if q is None:
            return False
        left = self.all & ~(q[0] | q[1] | q[2])
        for x in bits(left):
            if not any(self.close(add(q, x, i)) is not None for i in COLORS):
                return False
        return True

    def _domains(self, p: Pins) -> tuple[tuple[int, ...], ...]:
        if not self.look(p):
            return ((),) * self.n
        return tuple(tuple(i for i in COLORS if self.look(add(p, x, i))) for x in range(self.n))

    def _loose(self, p: Pins, x: int, y: int) -> bool:
        return all(self.look(add(add(p, x, i), y, j))
                   or self.look(add(add(p, x, j), y, i)) for i, j in COLOR_PAIRS)

    def free_scan(self, p: Pins) -> tuple[Optional[tuple[int, ...]], int]:
        """Either a free set of size 16, or the exact count of free sets of size <=15.

        prefix is increasing. 'once' and 'twice' record vertices having one
        or more and two or more neighbours respectively in the prefix.
        """
        choices = tuple(x for x, d in enumerate(self.domains(p)) if len(d) == 3)
        count = 0

        def visit(prefix: tuple[int, ...], start: int, once: int, twice: int):
            nonlocal count
            if len(prefix) == 16:
                return prefix
            count += 1
            for k in range(start, len(choices)):
                v = choices[k]
                ns = self.nb[v]
                if (once >> v) & 1 or (twice & ns):
                    continue
                if not all(self.loose(p, u, v) for u in prefix):
                    continue
                found = visit(prefix + (v,), k+1, once | ns, twice | (once & ns))
                if found is not None:
                    return found
            return None

        batch = visit((), 0, 0, 0)
        return (batch, -1) if batch is not None else (None, count)

    def trial(self, p: Pins, defaults: dict[int, int], selected: Iterable[int]):
        ds = [d if len(d) <= 2 else (-1,) for d in self.domains(p)]
        for x in selected:
            ds[x] = (defaults[x],)
        return _lists_sat(self.edges, ds)

    def valid(self, f: Coloring, p: Pins = EMPTY) -> bool:
        return (len(f) == self.n and all(i in COLORS for i in f)
                and all(f[x] != f[y] for x, y in self.edges)
                and all(f[x] == i for i in COLORS for x in bits(p[i])))

    def solve(self, p: Pins = EMPTY) -> Optional[Coloring]:
        if len(p) != 3 or any(s < 0 or s & ~self.all for s in p):
            raise ValueError("invalid pins")
        self.stats.clear()
        ans = self._search(p, 0)
        if ans is not None and not self.valid(ans, p):
            raise RuntimeError("internal error: invalid certificate")
        return ans

    def _search(self, p: Pins, depth: int) -> Optional[Coloring]:
        self.stats["nodes"] += 1
        self.stats["depth"] = max(self.stats["depth"], depth)
        ds = self.domains(p)
        if any(not d for d in ds):
            self.stats["empty-domain"] += 1
            return None
        full = tuple(x for x, d in enumerate(ds) if len(d) == 3)
        if not full:
            self.stats["binary"] += 1
            return _lists_sat(self.edges, list(ds))

        batch, m = self.free_scan(p)
        if batch is not None:
            self.stats["big"] += 1
            for colors in product(COLORS, repeat=16):
                q = p
                for x, i in zip(batch, colors):
                    q = add(q, x, i)
                out = self._search(q, depth+1)
                if out is not None:
                    return out
            return None

        # All nonfull vertices must admit a mutual colouring.
        if self.trial(p, {}, ()) is None:
            self.stats["conflict-0"] += 1
            return None
        defaults = {}
        for x in full:
            counts = [self.free_scan(add(p, x, i))[1] for i in COLORS]
            if min(counts) < 1:
                raise RuntimeError("freeness increased after pinning")
            defaults[x] = max(COLORS, key=counts.__getitem__)
            if any(4 * counts[i] > 3 * m for i in COLORS if i != defaults[x]):
                raise RuntimeError("the small-set contraction failed")
        result = self.trial(p, defaults, full)
        if result is not None:
            self.stats["all-defaults"] += 1
            return result
        for size in (1, 2):
            for t in combinations(full, size):
                if self.trial(p, defaults, t) is not None:
                    continue
                self.stats[f"conflict-{size}"] += 1
                for x in t:
                    for i in COLORS:
                        if i == defaults[x]:
                            continue
                        out = self._search(add(p, x, i), depth+1)
                        if out is not None:
                            return out
                return None
        raise RuntimeError("no binary obstruction was found")


def main():
    import argparse
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("input", help="JSON file or '-' for stdin")
    cfg = p.parse_args()
    if cfg.input == "-":
        obj = json.load(sys.stdin)
    else:
        with open(cfg.input, encoding="utf-8") as fh:
            obj = json.load(fh)
    solver = Solver(obj["n"], obj["edges"])
    pins = EMPTY
    for v, i in obj.get("pins", []):
        if i not in COLORS or not 0 <= v < solver.n:
            p.error("invalid pin")
        pins = add(pins, v, i)
    col = solver.solve(pins)
    print(json.dumps({"three_colorable": col is not None, "coloring": col,
                      "stats": dict(solver.stats)}))


if __name__ == "__main__":
    main()
