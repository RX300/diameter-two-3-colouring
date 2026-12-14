"""Checks from the manuscript's definitions. No solver or test-suite imports."""
from collections import Counter
from functools import cache
from itertools import combinations, product


COL = range(3)
EMPTY = frozenset()


def paired(cross=False, k=6):
    # A_i=i, B_i=i+k. After the incidence vertices, add t,a,b.
    edges = [(x, x+k) for x in range(k)]
    pairs = list(combinations(range(k), 2))
    for z, pair in enumerate(pairs, 2*k):
        edges.extend((z, i if i in pair else i+k) for i in range(k))
    t = 2*k + len(pairs)
    a, b = t+1, t+2
    edges += [(t, a), (t, b), (a, 0), (b, 1)]
    edges.extend((t, i+k) for i in range(k))
    edges.extend((w, z) for w in (a, b) for z in range(2*k, t))
    if cross:
        edges.append((a, b))
    return t + 3, edges


def mycielski_c5():
    cycle = [(x, (x+1)%5) for x in range(5)]
    return 11, cycle + [(x+5, y) for x,y in cycle] + [(x,y+5) for x,y in cycle] + [(x+5, 10) for x in range(5)]


def petersen():
    # Kneser KG(5,2), first four vertices form the star at zero.
    pairs = [set(pair) for pair in combinations(range(5),2)]
    return 10, [(i,j) for i,j in combinations(range(10),2) if not pairs[i] & pairs[j]]


def check(graph, cross=None, k=6):
    n, edges = graph
    V = range(n)
    N = [set() for _ in V]
    for x, y in edges:
        assert x != y
        N[x].add(y)
        N[y].add(x)
    assert all(y in N[x] or N[x] & N[y] for x,y in combinations(V,2))
    @cache
    def U(P):
        A = dict(P)
        if len(A) != len(P):
            return None
        while True:
            B = A.copy()
            for x in V:
                seen = {A[y] for y in N[x] if y in A}
                if len(seen) == 3 or A.get(x) in seen:
                    return None
                if len(seen) == 2:
                    B[x] = 3-sum(seen)
            if A == B:
                return frozenset(A.items())
            A = B

    def L(P):
        return U(P) is not None and all(any(U(P | {(x,i)}) is not None for i in COL) for x in V)

    def exists(P):
        A = U(P)
        if A is None:
            return False
        if len(A) == n:
            return True
        fixed = dict(A)
        x = max((x for x in V if x not in fixed), key=lambda x: (sum(y in fixed for y in N[x]), len(N[x])))
        return any(exists(A | {(x, i)}) for i in COL)

    assert all(L(EMPTY | {(x,i)}) for x in V for i in COL)
    if cross is None:
        # Direct exhaustive enumeration as an additional check in the small case.
        assert not exists(EMPTY)
        assert not any(all(f[x] != f[y] for x,y in edges) for f in product(COL, repeat=n))
        print("Mycielski C5, n=11: all vertices full, all 177147 complete assignments fail")
        return

    B = set(range(k))
    assert all(len(ns & B) <= 2 for ns in N)
    for x,y in combinations(B,2):
        assert not (y in N[x])
        for i,j in combinations(COL,2):
            assert L(EMPTY | {(x,i),(y,j)}) or L(EMPTY | {(x,j),(y,i)})

    c, p, q = 0, 1, 2
    Q = frozenset((x, c) for x in B)
    # Bit 0 reads p, bit 1 reads q. The sign in the low bit flips this.
    @cache
    def sep(P, m, n):
        return any(U(P | {(m//2, p + ((m%2)^i)), (n//2, p + ((n%2)^i^1))}) is not None for i in (0,1))

    def ranks(P):
        # Exact maximum clique by greedy independent-set colouring and branching.
        M = range(2*n)
        adj = [sum(1 << j for j in M if sep(P, i, j)) for i in M]
        assert all((nb >> i) & 1 == 0 for i,nb in enumerate(adj))
        best = 0
        def visit(vertices, depth):
            nonlocal best
            best = max(best,depth)
            left, count, order = vertices, 0, []
            while left:
                cls = left
                count += 1
                while cls:
                    bit = cls & -cls
                    v = bit.bit_length()-1
                    order.append((v,count))
                    left ^= bit
                    cls &= left & ~adj[v]
            for v,cap in reversed(order):
                if depth + cap <= best:
                    return
                visit(vertices & adj[v], depth + 1)
                vertices ^= 1 << v
        visit((1 << len(M)) - 1, 0)
        return best

    rp, rq = ranks(EMPTY), ranks(Q)
    if k == 4:
        assert (rp,rq) == (10,6)
        assert exists(Q)
        print("Petersen, free 4-set: parent/child ranks", rp,rq, "doubling would fail")
        return
    assert rp >= 2*rq
    assert exists(Q) == (not cross)

    counts = Counter()
    copies = [set() for _ in range(2*n)]
    for t in V:
        T = B - N[t] - {t}
        for u,v in combinations(T,2):
            pins = EMPTY | {(u,q), (v,p)}
            if not L(pins):
                u,v = v,u
                pins = EMPTY | {(u,q), (v,p)}
                assert L(pins)
            aa = N[t] & N[u] - N[v]
            bb = N[t] & N[v] - N[u]
            for a,b in product(aa,bb):
                for d,e in product(N[a]&N[v], N[b]&N[u]):
                    for h in COL:
                        C = U(pins | {(t,h)})
                        if C is None:
                            continue
                        counts["t=" + "cpq"[h]] += 1
                        counts["d=e"] += int(d==e)
                        counts["d=b"] += int(d==b)
                        counts["e=a"] += int(e==a)
                        x,y,flip = [(a,b,1), (t,d,0), (e,t,0)][h]
                        assert {(x,p), (y,q)} <= C
                        for s in (0,1):
                            X,Y = 2*x+(s^flip), 2*y+(s^flip)
                            assert sep(EMPTY,X,Y)
                            copies[2*t+s].update((X,Y))
    assert all(copies)
    assert counts["d=e"] > 0
    assert not cross or (counts["d=b"] > 0 and counts["e=a"] > 0)
    for m,n1 in combinations(range(2*n),2):
        if not sep(Q,m,n1):
            continue
        for i,j in product(copies[m],copies[n1]):
            assert i != j and sep(EMPTY,i,j)
            counts["cross-checks"] += 1
    print("paired+triangle" if cross else "paired", n, "Q U/L/global", U(Q) is not None, L(Q), exists(Q), "parent/child ranks", rp, rq, counts)


if __name__ == "__main__":
    check(mycielski_c5())
    check(petersen(),False,k=4)
    check(paired(),False)
    check(paired(True),True)
