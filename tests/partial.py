"""Independent check of every partial colouring on every labelled valid graph up to order five.

Run from the project root with
    python -B tests/partial.py
The output is deterministic JSON Lines. The base tests and solver are only read.
"""

from __future__ import annotations

from itertools import combinations, product
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from solver.d2color import Solver, EMPTY, add


def report(obj):
    print(json.dumps(obj, sort_keys=True), flush=True)


def graph_valid(n, edges):
    """Pairwise distances via the undirected edge set, independent of Solver."""
    e = set(edges)

    def adjacent(x, y):
        return (min(x, y), max(x, y)) in e

    return all(adjacent(x, y) or any(adjacent(x, z) and adjacent(y, z)
                                    for z in range(n))
               for x, y in combinations(range(n), 2))


def brute_partials(n, edges):
    """Enumerate all proper maps, forgetting every subset of their coordinates."""
    good = set()
    for f in product(range(3), repeat=n):
        if all(f[x] != f[y] for x, y in edges):
            for mask in range(1 << n):
                good.add(tuple(f[x] if (mask >> x) & 1 else -1 for x in range(n)))
    return good


def check(n):
    graphs = states = yes = pairs = 0
    largest = 0.0
    possible = list(combinations(range(n), 2))
    for mask in range(1 << len(possible)):
        edges = [e for i, e in enumerate(possible) if (mask >> i) & 1]
        if not graph_valid(n, edges):
            continue
        s = Solver(n, edges)
        graphs += 1
        good = brute_partials(n, edges)
        for partial in product((-1, 0, 1, 2), repeat=n):
            pins = tuple(sum(1 << v for v in range(n) if partial[v] == color)
                         for color in range(3))
            ans = s.solve(pins)
            if (ans is not None) != (partial in good):
                raise AssertionError(("decision", n, edges, partial, ans))
            if ans is not None:
                if not (len(ans) == n and all(c in (0, 1, 2) for c in ans)
                        and all(ans[x] != ans[y] for x, y in edges)
                        and all(c == -1 or ans[x] == c for x, c in enumerate(partial))):
                    raise AssertionError(("colouring", n, edges, partial, ans))
                yes += 1
            states += 1

            # This part checks the solver's own counts against the stronger
            # inequality proved in Review/TimeAudit.lean. No 16-set is possible.
            full = [x for x, d in enumerate(s.domains(pins)) if len(d) == 3]
            if full:
                _, m = s.free_scan(pins)
                for x in full:
                    child = [s.free_scan(add(pins, x, c))[1] for c in range(3)]
                    for i, j in combinations(range(3), 2):
                        if child[i] + child[j] > m:
                            raise AssertionError(("count", n, edges, partial, x, child, m))
                        pairs += 1
                    largest = max(largest, sorted(child)[1] / m)

    return dict(graphs=graphs, partials=states, yes=yes, no=states - yes,
                child_pair_checks=pairs, max_nondefault_ratio=largest)


def check_later_large_branch():
    """Add two edges to make the first ten assignments fail in the supplied example."""
    obj = json.loads((ROOT / "tests" / "free16.json").read_text(encoding="utf-8"))
    extra = [(28, 29), (30, 31)]
    edges = [tuple(e) for e in obj["edges"]] + extra
    n = obj["n"]
    s = Solver(n, edges)
    batch, _ = s.free_scan(EMPTY)
    ans = s.solve()
    if not (batch == tuple(range(16)) and ans is not None and len(ans) == n
            and all(c in (0, 1, 2) for c in ans) and all(ans[x] != ans[y] for x, y in edges)
            and s.stats["big"] == 1 and s.stats["empty-domain"] == 10 and s.stats["nodes"] == 12):
        raise AssertionError(("later branch", batch, ans, s.stats))
    return dict(case="free16_later_success", n=n, m=len(edges), extra_edges=extra,
                batch=batch, first16=ans[:16], stats=dict(s.stats), proper=True)


def main():
    rows = []
    for n in range(6):
        result = check(n)
        rows.append(result)
        report(dict(n=n, **result))
    totals = {k: sum(row[k] for row in rows)
              for k in ("graphs", "partials", "yes", "no", "child_pair_checks")}
    totals["max_nondefault_ratio"] = max(row["max_nondefault_ratio"] for row in rows)
    report(dict(total=totals, mismatches=0))
    report(check_later_large_branch())
    report(dict(status="passed"))


if __name__ == "__main__":
    main()
