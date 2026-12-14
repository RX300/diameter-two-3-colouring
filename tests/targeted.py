"""Target the 16-vertex rule, propagation, partial pins, and the binary test.

Run from the project root with python tests/targeted.py
"""
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
import random

from exhaustive import oracle, diameter_test
from d2color import Solver, EMPTY, COLORS, add, bits, _lists_sat

ROOT = Path(__file__).resolve().parents[1]


def example(k):
    # Paired vertices a_i, b_i. Every added vertex picks a_i for a two-element
    # set of indices and b_i otherwise. Each a_i can have either of two colours
    # independently. All added vertices use the third colour.
    edges = [(i, k+i) for i in range(k)]
    for j, pair in enumerate(combinations(range(k), 2), start=2*k):
        edges.extend((j, i if i in pair else i+k) for i in range(k))
    return j+1, edges


def myc(n, e):
    return 2*n + 1, (e + [(x+n, y) for x, y in e] + [(x, y+n) for x, y in e]
                    + [(i+n, 2*n) for i in range(n)])


def slow_close(s, pins):
    a = {(x, c) for c in COLORS for x in bits(pins[c])}
    while True:
        prev = len(a)
        if len({x for x, _ in a}) != prev:
            return None
        for x in range(s.n):
            seen = {c for y, c in a if (s.nb[x] >> y) & 1}
            if len(seen) == 3 or any((x, c) in a for c in seen):
                return None
            if len(seen) == 2:
                a.add((x, 3 - sum(seen)))
        if prev == len(a):
            return tuple(sum(1 << x for x, i in a if i == c) for c in COLORS)


def binary_audit(rng, count):
    for _ in range(count):
        n = rng.randrange(1, 10)
        edges = [(x, y) for x, y in combinations(range(n),2) if rng.random() < 0.4]
        ds = [tuple(rng.sample(COLORS, rng.choice((1,2,2,2)))) for _ in range(n)]
        f = _lists_sat(edges, ds)
        ok = any(all(g[x] != g[y] for x, y in edges) for g in product(*ds))
        assert (f is not None) == ok
        if f is not None:
            assert all(f[x] in d for x, d in enumerate(ds)) and all(f[x] != f[y] for x, y in edges)
    print(json.dumps({"binary_instances":count, "mismatches":0}), flush=True)


def check(s, pins=EMPTY):
    f = s.solve(pins)
    assert (f is not None) == oracle(s.n, s.edges, pins)
    if f is not None:
        assert s.valid(f, pins)
    return f


def main():
    rng = random.Random(20261214)
    n, e = example(16)
    s = Solver(n, e)
    assert s.free_scan(EMPTY)[0] == tuple(range(16))
    f = check(s)
    assert f is not None and s.stats["big"] == 1
    out = {"n":n,"edges":e}
    assert json.loads((ROOT / 'tests' / 'free16.json').read_text(encoding='utf-8')) == json.loads(json.dumps(out))
    print(json.dumps({"case":"free16","n":n,"m":len(e),"first_sixteen":f[:16],
                      "stats":dict(s.stats),"proper":s.valid(f)}),flush=True)
    # The following family has diameter two and no triangles, starting at C5.
    n, e = 5, [(i,(i+1) % 5) for i in range(5)]
    for _ in range(3):
        s = Solver(n, e)
        f = check(s)
        assert (f is not None) == (n == 5)
        print(json.dumps({"case":"Mycielski", "n":n, "m":len(e),
                          "colorable":f is not None,"stats":dict(s.stats)}), flush=True)
        n, e = myc(n, e)
    binary_audit(rng, 4000)
    tally = Counter()
    profiles = Counter()
    while tally["trials"] < 2048:
        n = rng.randrange(5, 16)
        planted = rng.randrange(3) != 0
        colors = [i % 3 for i in range(n)]
        rng.shuffle(colors)
        prob = rng.uniform(.55, .96) if planted else rng.uniform(.3,.75)
        edges = [(x,y) for x,y in combinations(range(n),2)
                 if (not planted or colors[x]!=colors[y]) and rng.random() < prob]
        if not diameter_test(n, edges):
            continue
        s = Solver(n,edges)
        p = EMPTY
        for x in rng.sample(range(n),rng.randrange(min(n,5)+1)):
            c = colors[x] if planted and rng.random()<.7 else rng.randrange(3)
            p = add(p,x,c)
        if rng.random()<.03:
            p = add(add(p,0,0),0,1)
        assert slow_close(s,p) == s.close(p)
        alt = [slow_close(s,add(p,v,i)) is not None for v in range(n) for i in COLORS]
        assert s.look(p) == (slow_close(s,p) is not None and
                             all(any(alt[j:j+3]) for j in range(0,len(alt),3)))
        f = check(s,p)
        tally['trials']+=1
        tally['pinned' if p != EMPTY else 'no_pins']+=1
        tally['yes' if f is not None else 'no']+=1
        profiles.update({k:v for k,v in s.stats.items() if k!='depth'})
    print(json.dumps({"random":dict(tally),"stats":dict(profiles),"mismatches":0}),flush=True)
    print(json.dumps({"status":"passed"}),flush=True)


if __name__ == "__main__":
    main()
