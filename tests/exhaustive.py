"""Cross-check the reference implementation on all isomorphism classes through n=9.

Usage from the project root: python tests/exhaustive.py --max-n 9 --jobs 4
Only verification needs igraph and python-sat. The solver has no dependencies.
"""
from pathlib import Path
import argparse
import itertools
import json
from multiprocessing import Pool
from collections import Counter
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "solver"))
from d2color import Solver, EMPTY, bits
from pysat.solvers import Solver as SAT

# Total numbers of simple unlabelled graphs, including disconnected ones.
TOTAL = (1, 1, 2, 4, 11, 34, 156, 1044, 12346, 274668)
IJ = [[(x, y) for y in range(n) for x in range(y)] for n in range(len(TOTAL))]


def decode(n, code):
    return [IJ[n][k] for k in bits(code)]


def diameter_test(n, edges):
    nb = [{i} for i in range(n)]
    for x, y in edges:
        nb[x].add(y)
        nb[y].add(x)
    return all(nb[i] & nb[j] for i, j in itertools.combinations(range(n), 2))


def canonical(n, edges):
    # igraph 1.0.0 returns the old index for each new position.
    import igraph as ig
    g = ig.Graph(n=n, edges=edges, directed=False)
    perm = g.canonical_permutation()
    inv = [0] * n
    for i, j in enumerate(perm):
        inv[j] = i
    mask = 0
    for x, y in edges:
        i, j = inv[x], inv[y]
        if i > j:
            i, j = j, i
        mask |= 1 << (j*(j-1)//2 + i)
    return mask


def extend(arg):
    n, code = arg
    old = decode(n-1, code)
    return {canonical(n, old + [(i, n-1) for i in bits(s)]) for s in range(1 << (n-1))}


def oracle(n, edges, p=EMPTY):
    """Exactly-one encoding. No propagation, ranking or branching from the proof is used."""
    with SAT(name='glucose4') as solver:
        for x in range(n):
            a, b, c = (3*x+i for i in (1,2,3))
            solver.add_clause([a,b,c])
            for u, v in ((a,b), (a,c), (b,c)):
                solver.add_clause([-u,-v])
        for x, y in edges:
            for k in (1,2,3):
                solver.add_clause([-3*x-k, -3*y-k])
        for i, mask in enumerate(p):
            for x in bits(mask):
                solver.add_clause([3*x+i+1])
        return solver.solve()


def check(arg):
    n, code = arg
    edges = decode(n, code)
    if not diameter_test(n, edges):
        return None
    s = Solver(n, edges)
    col = s.solve()
    yes = oracle(n, edges)
    if (col is not None) != yes:
        raise AssertionError((n, code, edges, col, yes))
    if n <= 6:
        brute = any(all(f[x] != f[y] for x,y in edges)
                    for f in itertools.product(range(3), repeat=n))
        if yes != brute:
            raise AssertionError((n, code, yes, brute))
    return yes, dict(s.stats)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--max-n", type=int, choices=range(10), default=9)
    p.add_argument("--jobs", type=int, default=2)
    a = p.parse_args()
    start = time.monotonic()
    reps = {0}
    import igraph, pysat
    print(json.dumps({"python":sys.version.split()[0], "python-sat":pysat.__version__,
                      "igraph":igraph.__version__, "jobs":a.jobs}), flush=True)
    total = Counter()
    with Pool(a.jobs) as pool:
        for n in range(a.max_n+1):
            if n:
                nxt = set()
                for more in pool.imap_unordered(extend, ((n,c) for c in reps), chunksize=6):
                    nxt.update(more)
                reps = nxt
            if len(reps) != TOTAL[n]:
                raise RuntimeError(f"bad canonical enumeration at {n}: {len(reps)}")
            count = Counter()
            mxnodes = mxdepth = 0
            for row in pool.imap_unordered(check, ((n,c) for c in reps), chunksize=64):
                if row is None:
                    continue
                yes, stats = row
                count["graphs"] += 1
                count["yes" if yes else "no"] += 1
                mxdepth = max(mxdepth, stats.pop("depth", 0))
                mxnodes = max(mxnodes, stats["nodes"])
                count.update(stats)
            total.update(count)
            print(json.dumps({"n":n, "all_classes":len(reps), **count, "max_depth":mxdepth,
                              "max_nodes":mxnodes, "elapsed_s":round(time.monotonic()-start,2)}),
                  flush=True)
    print(json.dumps({"total":dict(total), "mismatches":0, "status":"passed"}), flush=True)


if __name__ == "__main__":
    main()
