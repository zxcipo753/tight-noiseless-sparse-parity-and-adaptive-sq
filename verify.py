#!/usr/bin/env python3
"""Finite checks for the one-pass and statistical query bounds. Python 3.8+."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, log2, ceil, log
from time import perf_counter


try:
    popcount = int.bit_count
except AttributeError:  # Python 3.8 and 3.9
    def popcount(x):
        return bin(x).count("1")


def masks(n, k):
    return tuple(x for x in range(1 << n) if popcount(x) == k)


def parity(x, s):
    return popcount((x & s)) & 1


def agrees(a, s):
    return parity(a >> 1, s) == (a & 1)


def add_vector(space, v):
    return space | frozenset(x ^ v for x in space)


ZERO = frozenset([0])


def subspaces(n, r):
    spaces = {ZERO}
    for _ in range(r):
        spaces = {add_vector(B, v) for B in spaces for v in range(1, 1 << n) if v not in B}
    return sorted(spaces, key=lambda B: sorted(B))


def pivot_set(n, B):
    d = len(B).bit_length() - 1
    return next(U for U in masks(n, d) if len({s & U for s in B}) == len(B))


def independent_indices(secrets, p):
    def extend(B, inds):
        if len(inds) == p:
            yield inds
        else:
            for i in range(inds[-1] + 1 if inds else 0, len(secrets)):
                if secrets[i] not in B:
                    yield from extend(add_vector(B, secrets[i]), inds + (i,))
    return tuple(extend(ZERO, ()))


def independent_mass(vec, inds, p):
    total = 0
    for I in inds:
        term = 1
        for i in I:
            term *= vec[i]
        total += term
    return total * factorial(p)


def rank_checks():
    num = 0
    for n in range(2, 7):
        for d in range(min(n, 3) + 1):
            for B in subspaces(n, d):
                U = pivot_set(n, B)
                for k in range(1, n // 2 + 1):
                    S = masks(n, k)
                    for h in range(1, k + 1):
                        small = [s for s in S if s in B and popcount((s & U)) < h]
                        assert len(small) <= sum(comb(d, i) for i in range(h))
                        for s in S:
                            m = popcount((s & U))
                            assert comb(m, h) >= int(m >= h)
                        num += 1
    for n, k, p in [(3, 2, 2), (4, 2, 3), (5, 2, 3), (6, 3, 4)]:
        S = masks(n, k)
        inds = independent_indices(S, p)
        flats = subspaces(n, p - 1)
        rows = range(2 << n)
        for I in inds:
            assert sum(all(agrees(a, S[i]) for i in I) for a in rows) * (1 << p) == len(rows)
        vectors = product(range(3), repeat=len(S)) if n <= 4 else (
            [(j*j + i*j + i**3 + 7) % 11 for j in range(len(S))] for i in range(8))
        for vec in vectors:
            tail = min(sum(v for v, s in zip(vec, S) if s not in B) for B in flats)
            assert tail ** p <= independent_mass(vec, inds, p) <= sum(vec) ** p
    print("rank, pivots, independent tuples and weighted deletion:", num, "pivot tests")


def triangular(a, b):
    return sum(F((x - y)**2, x + y) for x, y in zip(a, b) if x + y)


def tiny_exhaustive():
    # All binary-output row partitions (8 rows), compressed by their exact counts.
    n, S = 2, (1, 2)
    D = 2 << n
    types = Counter()
    for bits in range(1 << D):
        rows = [a for a in range(D) if bits >> a & 1]
        types[(len(rows),) + tuple(2*sum(agrees(a, s) for a in rows) for s in S)] += 1
    states = {}
    for key in types:
        states[key] = tuple((x, D - x) for x in key)
    total, best = 0, 0
    # Every width-two deterministic 2-step program, fixed start. Optimize the leaf rule.
    for first, c1 in types.items():
        for left, c2 in types.items():
            for right, c3 in types.items():
                total += c1*c2*c3
                end = [t*l + (D-t)*r for t, l, r in zip(first, left, right)]
                for p in end[1:]:
                    assert 0 <= p <= D*D
                best = max(best, max(end[1:]) + D*D - min(end[1:]))
                for i in (1, 2):
                    # The posterior at a merged leaf is a likelihood-weighted average.
                    for w in (0, 1):
                        q = [(states[first][0][v] * states[t][0][w]) for v, t in enumerate((left, right))]
                        m = [(states[first][i][v] * states[t][i][w]) for v, t in enumerate((left, right))]
                        assert sum(m) == (end[i] if w == 0 else D*D - end[i])
                        assert sum(q) == (end[0] if w == 0 else D*D - end[0])
                        assert all(x or not y for x, y in zip(q, m))
                        assert triangular([sum(m)], [sum(q)]) <= triangular(m, q)
    assert total == 1 << 24
    assert F(best, 2*D*D) == F(7, 8)
    print("width 2, n=2, T=2:", total, "programs by counts, best success", F(best, 2*D*D))


def level_checks():
    for r in range(1, 31):
        for j in range(r + 1):
            assert comb(2*r, 2*j) <= comb(r, j)*(2*r-1)**j
    for n in (2, 3):
        D = 2 << n
        for k in range(1, n + 1):
            S = masks(n, k)
            # Gray-code every cell in the row alphabet, including very small cells.
            z, vec, last = 0, [0]*len(S), 0
            for number in range(1, 1 << D):
                bits = number ^ (number >> 1)
                a = (last ^ bits).bit_length()-1
                diff = 1 if bits >> a & 1 else -1
                z += diff
                for i, s in enumerate(S):
                    vec[i] += diff*(2*agrees(a, s) - 1)
                last = bits
                energy = sum(v*v for v in vec)
                for r in (1, 2, 3, 5):
                    assert energy**r * z <= (z*z*(2*r-1)**k)**r * D
    for m in range(0, 13):
        t = F(m, 3)
        for i in range(-9, 10):
            u = F(i, 9)
            phi = lambda v: (v-1)**2/(1+v)
            b = t*(1+u)
            diff = phi(b) - phi(t) - (1-4/(1+t)**2)*t*u
            assert diff == 4*t*t*u*u/((1+t)**2*(1+b)) <= 4*u*u
    print("one-row inequality: all cells for n=2,3, four moments plus curvature")


class TestProgram:
    def __init__(self, n, k, length, width, seed, H, transition=None):
        self.n, self.k, self.T, self.W = n, k, length, width
        self.D, self.H = 2 << n, H
        self.S = masks(n, k)
        self.N = len(self.S)
        self.idx = range(self.N)
        self.states = range(width)
        self.rows = range(self.D)
        self.ok = [[agrees(a, s) for s in self.S] for a in self.rows]
        self.trans = [None]
        for j in range(1, length+1):
            table = []
            for v in self.states:
                f = (seed + j + 2*v) % self.N
                g = (f+1+seed%2) % self.N
                row = []
                for a in self.rows:
                    if transition is not None:
                        w = transition(j, v, a, self.ok[a])
                        assert w in self.states
                    elif seed % 3 == 0:
                        w = (v + self.ok[a][seed % self.N]) % width
                    elif seed % 3 == 1:
                        w = (v + self.ok[a][f] + 2*self.ok[a][g] + (a >> j & 1)) % width
                    else:
                        w = (v + self.ok[a][f] + (self.ok[a][g] and not (a & 2))) % width
                    row.append(w)
                table.append(row)
            self.trans.append(table)
        self.bad = {}
        self.test_count = 0
        self.suffixes()

    def posterior_checks(self):
        # Reference implementation 1 propagates joint counts by Bayes' rule on the
        # observed row and by conditional expectation at each state merge.
        joint = {0: [1]*self.N}
        edges = 0
        for t in range(1, self.T+1):
            nxt = defaultdict(lambda: [0]*self.N)
            for v, vec in joint.items():
                mass = sum(vec)
                prior = [F(c,mass) for c in vec]
                for x in range(self.D//2):
                    total = 0
                    for y in (0,1):
                        a = 2*x+y
                        ok = self.ok[a]
                        likelihood = sum((q for q,b in zip(prior,ok) if b), F())
                        total += likelihood
                        if likelihood == 0:
                            continue
                        post = [q/likelihood if b else F() for q,b in zip(prior,ok)]
                        assert sum(post) == 1
                        w = self.trans[t][v][a]
                        dest = nxt[w]
                        for l,prob in enumerate(post):
                            amount = mass*likelihood*prob
                            assert amount.denominator == 1
                            dest[l] += amount.numerator
                        edges += 1
                    assert total == 1
            # Reference implementation 2 enumerates all input strings directly.
            truth = defaultdict(lambda:[0]*self.N)
            for l,s in enumerate(self.S):
                for xs in product(range(self.D//2),repeat=t):
                    v = 0
                    for j,x in enumerate(xs,1):
                        v = self.trans[j][v][2*x+parity(x,s)]
                    truth[v][l] += 1
            assert dict(nxt) == dict(truth)
            for w,vec in truth.items():
                assert sum(F(c,sum(vec))**2 for c in vec) >= F(1,self.N)
            joint = nxt
        return edges

    def suffixes(self):
        # Definition by enumerating all words starting at *every* state. Q uses counts,
        # the planted process contributes 2^length if a word is consistent, 0 otherwise.
        for t in range(1, self.T + 1):
            for i in range(t):
                for u in self.states:
                    Q = Counter()
                    K = defaultdict(Counter)
                    for word in product(self.rows, repeat=t-i):
                        hist = [u]
                        alive = set(self.idx)
                        for b, a in enumerate(word, i+1):
                            hist.append(self.trans[b][hist[-1]][a])
                            alive = {l for l in alive if self.ok[a][l]}
                            if b < t:
                                for c in range(i, b):
                                    alive -= self.bad[c, b, hist[c-i], hist[-1]]
                        w = hist[-1]
                        Q[w] += 1
                        for l in alive:
                            K[w][l] += 1 << (t-i)
                    for w in self.states:
                        self.bad[i,t,u,w] = {l for l in self.idx if K[w][l] > self.H * Q[w]}
                        assert all(K[w][l] <= self.H * Q[w] for l in set(self.idx)-self.bad[i,t,u,w])
                        self.test_count += len(self.bad[i,t,u,w])
                    assert sum(Q[w]*len(self.bad[i,t,u,w]) for w in self.states)*self.H <= self.N*self.D**(t-i)

    def exact_paths(self, t, j):
        # Alternative forward propagation with all snapshots, before tests ending at t.
        # Counts use denominator D^r, with the hidden-support prior still factored out.
        levels = [{((0,), -1): (1, [1]*self.N)}]
        for r in range(1, t+1):
            nxt = defaultdict(lambda: [0, [0]*self.N])
            for (hist, saved), (q, weights) in levels[-1].items():
                for a in self.rows:
                    v = self.trans[r][hist[-1]][a]
                    z = hist + (v,), (a if j == r else saved)
                    out = nxt[z]
                    out[0] += q
                    for l in self.idx:
                        if not self.ok[a][l] or not weights[l]:
                            continue
                        if r < t and any(l in self.bad[b,r,hist[b],v] for b in range(r)):
                            continue
                        out[1][l] += 2*weights[l]
            levels.append(nxt)
        return levels

    def project(self, levels, i, t, j, h):
        R = masks(self.n, h)
        B, L = len(R), comb(self.k, h)
        supersets = [[l for l,s in enumerate(self.S) if s & b == b] for b in R]
        for r, lev in enumerate(levels):
            zmap = defaultdict(lambda: [0, [0]*self.N])
            for (hist, saved), (q, vec) in lev.items():
                z = (hist[-1], hist[i] if i <= r else -1, hist[j-1] if j-1 <= r else -1, saved)
                rec = zmap[z]
                rec[0] += q
                for l, m in enumerate(vec):
                    rec[1][l] += m
            excess = 0
            assert sum(q for q,_ in zmap.values()) == self.D**r
            for q, vec in zmap.values():
                assert max(vec) <= (4 if r == t else 2) * self.H**3 * q
                for inds in supersets:
                    excess += max(0, B*sum(vec[l] for l in inds) - q*self.N*L)
            pos = F(excess, self.D**r * B * self.N * L)
            assert 4 * pos**2 * self.N*L <= r*r*2*self.H**3*B
            if r:
                assert 4 * max(0, pos - prev)**2 * self.N*L <= 2*self.H**3*B
            prev = pos
        return pos

    def prune(self, i, t, u, w, p, flats, indep, cuts):
        # The auxiliary process never uses the interval stops.
        target = self.bad[i,t,u,w]
        cur = {(0, 0 if i == 0 else -1): (1, [int(l in target) for l in self.idx])}
        for j in range(1, t+1):
            nxt = defaultdict(lambda: [0, [0]*self.N])
            for (v, snap), (q, vec) in cur.items():
                after = im = 0
                for a in self.rows:
                    b = [2*m if ok else 0 for m, ok in zip(vec, self.ok[a])]
                    U = max(flats, key=lambda Flt: sum(m for m,s in zip(b,self.S) if s in Flt))
                    if j-1 < i or snap == u:
                        cuts[u,w,j,v,a] = U
                    tail = [0 if s in U else m for m,s in zip(b,self.S)]
                    mass = independent_mass(b, indep, p)
                    assert sum(tail)**p <= mass
                    after += sum(tail)**p
                    im += mass
                    vv = self.trans[j][v][a]
                    out = nxt[vv, vv if j == i else snap]
                    out[0] += q
                    for l in self.idx:
                        out[1][l] += tail[l]
                assert after <= im == self.D*independent_mass(vec, indep, p) <= self.D*sum(vec)**p
            old = sum(F(sum(v)**p, q**(p-1)) for q,v in cur.values())
            new = sum(F(sum(v)**p, q**(p-1)) for q,v in nxt.values())
            assert new <= self.D*old
            cur = nxt
        q, vec = cur.get((w,u), (0, [0]*self.N))
        assert sum(vec)**p <= self.D**t * q**(p-1)*len(target)**p
        return q, sum(vec)

    def verify(self, p):
        flats = subspaces(self.n, p-1)
        pivots = {U:pivot_set(self.n,U) for U in flats}
        indep = independent_indices(self.S,p)
        lost = removed = raw_late = 0
        self.survivors = {}
        for t in range(1, self.T+1):
            by_edge = {j:self.exact_paths(t,j) for j in range(1,t+1)}
            denom = self.N*self.D**t
            union = 0
            mass_alive = 0
            clean = defaultdict(lambda: [0]*self.N)
            for (hist,_), (_,vec) in by_edge[1][-1].items():
                for l, val in enumerate(vec):
                    mass_alive += val
                    if any(l in self.bad[i,t,hist[i],hist[t]] for i in range(t)):
                        union += val
                    else:
                        clean[hist[t]][l] += val
            assert F(mass_alive,denom) == 1 - lost
            lost += F(union,denom)
            assert sum(max(vec) for vec in clean.values()) <= self.H*self.D**t
            layer_sum = 0
            for i in range(t):
                cuts = {}
                kept = qsum = qbad = actual = 0
                for u,w in product(self.states, repeat=2):
                    q, m = self.prune(i,t,u,w,p,flats,indep,cuts)
                    kept += m
                    qsum += q
                    qbad += q*len(self.bad[i,t,u,w])
                self.survivors[i,t] = F(kept,denom)
                assert qsum == self.D**t and qbad*self.H <= denom
                assert (F(kept,denom)**p)*self.H**(p-1) <= self.W**2
                charge = 0
                for j,levs in by_edge.items():
                    subtotal = 0
                    large = Counter()
                    for (hist,a), (_,vec) in levs[-1].items():
                        u,w,v = hist[i],hist[-1],hist[j-1]
                        U = cuts[u,w,j,v,a]
                        for l, val in enumerate(vec):
                            if j == 1 and l in self.bad[i,t,u,w]:
                                actual += val
                            if self.S[l] in U:
                                subtotal += val
                                c = popcount((self.S[l] & pivots[U]))
                                large[c] += val
                    for h in range(1,self.k+1):
                        pos = self.project(levs,i,t,j,h)
                        L, B = comb(self.k,h), comb(self.n,h)
                        cap = sum(comb(p-1,b) for b in range(h))
                        assert F(sum(m for c,m in large.items() if c<h),denom) <= 4*self.H**3*cap/self.N
                        assert F(sum(m for c,m in large.items() if c>=h),denom) <= L*(F(comb(p-1,h),B)+pos)
                    charge += subtotal
                assert actual <= kept + charge
                if i > 0:
                    raw_late += actual
                removed += charge
                layer_sum += actual
            assert union <= layer_sum
        # Independent direct recount over planted input words incl. every final test.
        final_bad = 0
        for sidx,s in enumerate(self.S):
            for xs in product(range(1 << self.n), repeat=self.T):
                hist = [0]
                for t,x in enumerate(xs,1):
                    a = 2*x+parity(x,s)
                    hist.append(self.trans[t][hist[-1]][a])
                    if any(sidx in self.bad[i,t,hist[i],hist[-1]] for i in range(t)):
                        final_bad += 1
                        break
        assert F(final_bad,self.N*(1 << (self.n*self.T))) == lost
        return self.test_count, lost, raw_late, removed


def interval_checks():
    tests = [(3,1,3,2,0,F(3,2),2), (3,2,3,3,1,F(6,5),2),
             (4,2,3,2,2,F(5,4),3), (4,2,3,3,3,F(7,4),2),
             (4,2,3,3,4,F(9,8),3), (3,2,4,2,5,F(3,2),2),
             (3,2,4,3,1,F(7,6),2)]
    late = edges = 0
    for n,k,T,W,seed,H,p in tests:
        case = TestProgram(n,k,T,W,seed,H)
        edges += case.posterior_checks()
        cnt, loss, later, ch = case.verify(p)
        late += later
        print("interval tests", (n,k,T,W,seed,str(H),p), "flags",cnt,"first failure",loss)
        assert ch > 0 or (cnt == 0 and loss == 0)
    assert late > 0
    # Two further tests force positive mass at the selected endpoints.
    single = TestProgram(4,2,1,5,1,F(3,2))
    single.verify(2)
    assert single.survivors[0,1] == F(1,24)

    def merge_step(j, v, a, ok):
        if j == 1:
            return (a >> 5) & 1
        return int(all(ok[i] for i in (0,1,2,3+v)))

    merged = TestProgram(5,1,2,2,0,F(3,2),merge_step)
    merged.verify(2)
    # The full interval lists just the three common coordinates. The last
    # two have relative masses 1/2 and 3/4 after the first deletion. At
    # the second row all four tests pass with reference probability 1/16.
    assert merged.bad[0,2,0,1] == {0,1,2}
    for v in merged.states:
        assert merged.bad[1,2,v,1] == {0,1,2,3+v}
    assert merged.survivors[0,2] == F(1,80)
    assert merged.survivors[1,2] == F(1,32)
    print("positive survivor masses:", single.survivors[0,1],
          merged.survivors[0,2], merged.survivors[1,2])
    print('raw posterior updates and state merges:',edges,'positive row transitions')


def sparse_checks():
    checked = 0
    for n in range(2, 10):
        for k in range(1, n//2+1):
            S = masks(n,k)
            N = len(S)
            assert (N*k**k >= n**k and N*factorial(k) <= n**k)
            for delta in {s ^ t for s in S for t in S if s != t}:
                assert sum(parity(x, delta) for x in range(1<<n)) == (1 << (n-1))
            # Exact information bound, counting all input matrices for tiny cases.
            if n <= 4:
                for m in (1,2,3):
                    count = 0
                    for xs in product(range(1<<n), repeat=m):
                        synd = [tuple(parity(x,s) for x in xs) for s in S]
                        count += sum(y == synd[0] for y in synd[1:])
                        assert len(set(synd)) <= min(N, 1 << m)
                    assert count*(1<<m) == (N-1)*(1 << (m*n))
            for b in range(k,n+1):
                # Partition into groups, assign each support to its first union.
                step = b // k
                groups = [set(range(i, min(i+step, n))) for i in range(0, n, step)]
                assert k <= len(groups) <= n and len(groups)*b <= 3*n*k
                blocks = [set.union(*choice) for choice in combinations(groups,k)]
                assert max(map(len, blocks)) <= b
                assigned = [next(i for i,block in enumerate(blocks) if set(u) <= block)
                            for u in combinations(range(n),k)]
                assert len(assigned) == N and len(blocks) == comb(len(groups), k)
                assert 4*(N-1) < (1 << ((N-1).bit_length()+2))
                R = masks(n,b)
                q = comb(b,k)
                contained = sum((U & S[0]) == S[0] for U in R)
                assert contained*N == len(R)*q
                assert q*k**k >= b**k
                A = ceil((log(N)+1)*N/q)
                r = ceil(log2(N)+log2(log(N)+2))+3
                assert A*q*8 <= 1 << r
                assert N*(N-q)**A < N**A
                if n <= 6:
                    # Greedy covering, then compute exactly the probability of any
                    # consistent false candidate in each block by a mask-valued DP.
                    left = set(S)
                    cover = []
                    while left:
                        cand = max(([s for s in S if s & u == s] for u in R),
                                   key=lambda x:len(set(x)&left))
                        left.difference_update(cand)
                        cover.append(cand)
                    assert len(cover) <= A
                    for block in cover:
                        false = [s for s in block if s != S[0]]
                        one = Counter(sum((parity(x,s ^ S[0]) == 0)<<i for i,s in enumerate(false))
                                      for x in range(1<<n))
                        dist = {(1<<len(false))-1:1}
                        for _ in range(r):
                            next_dist = Counter()
                            for orig,mass in dist.items():
                                for pat,mult in one.items():
                                    next_dist[orig & pat] += mass*mult
                            dist = next_dist
                        bad = sum(v for u,v in dist.items() if u)
                        assert bad*(1<<r) <= len(false)*(1 << (n*r))
                checked += 1
    # Width for overlapping batches, including odd M and exact powers.
    for N in range(16,4097):
        z = 1
        while z*z < N:
            z += 1
        for M in range((N-1).bit_length(), 2*(N-1).bit_length()+2):
            reserve = z if 2**M < N*N else 0
            assert (2**M-N+reserve)**2 >= 2**M
            if reserve:
                assert max(N-reserve+j-1+2 for j in range(1,reserve)) <= N
    # Joint survival for all pairs of wrong hypotheses. Windows of
    # lengths 2 and 3 share two rows, with one test starting later.
    S = masks(4,2)
    for target in S:
        for a,b in combinations([s for s in S if s != target],2):
            joint = sum(not parity(y,a^target) and not parity(z,a^target)
                        and not parity(x,b^target) and not parity(y,b^target)
                        and not parity(z,b^target)
                        for x,y,z in product(range(16),repeat=3))
            assert 32*joint == 16**3
    # Finite coding weights and the overflow budget at large widths.
    weights = [((a+1)**2-1).bit_length() for a in range(1,80)]
    assert all(w <= 2*a and (1<<w) >= (a+1)**2
               for a,w in enumerate(weights,1))
    assert sum(F(1,2**w) for w in weights) < 1
    assert sum(F(w,2**a) for a,w in enumerate(weights,1)) < 4
    assert sum(F(w*w,2**a) for a,w in enumerate(weights,1)) < 24
    for M in (65536,100000,2**24,2**32):
        u,L = M//65536,M+4
        assert 4*u+((L+1)**2-1).bit_length() <= M//8
        assert L*24*u*64*16 < M*M
    # Exact small prefix counts conditional on the first k-1 true
    # columns being zero. Zero and label masks can overlap.
    for n,k,t in [(4,2,2),(5,3,2),(5,2,3),(6,4,2)]:
        good = extra = 0
        target = (1<<k)-1
        for rows in product(range(1<<n),repeat=t):
            if any(x & ((1<<(k-1))-1) for x in rows):
                continue
            good += 1
            zero = match = (1<<n)-1
            for x in rows:
                zero &= ~x
                match &= x if parity(x,target) else ~x
            alive = zero | match
            assert (alive & target) == target
            extra += popcount(alive & ~target)
        assert good*2**(t*(k-1)) == 2**(n*t)
        assert extra*2**t <= 2*(n-k)*good
    for n,k in [(2**22,2),(2**30,3),(2**40,5)]:
        N = comb(n,k)
        R = (N*N-1).bit_length()
        for M in (n//8,n,8*n):
            d = M//(2*R)-1
            t = ((8*n-1)//d).bit_length()
            assert d>=2*k and (1<<t)*d>=8*n
            assert M//4+(d+1)*R <= 3*M//4
    for n in (2**16, 2**20, 2**30):
        for k in list(range(2,66)) + [97,127,128,192,512,1000]:
            N = comb(n,k)
            h = max(1,k//16)
            L, B = comb(k,h), comb(n,h)
            assert 32*h >= k and (L*B)**4 <= N**3
            assert sum(comb(n,i) for i in range(h)) <= L*B
            for p in (2,3,32,512,2**14):
                assert L*comb(p-1,h)*n**h <= (96*p)**h*B
    # At M=floor(n*ell/2^28), p<=4+128*n/2^28 for n=2^a here.
    # Use lower<=ell<=a*k. At T=2^u every term in the final bound
    # on success is <=1/16. This avoids constructing enormous supports.
    for a, k, u in ((40, 256, 14), (64, 1024, 32), (128, 2048, 128)):
        lower = k*(a - (k-1).bit_length())
        p_cap = 4 + 128*(1 << (a-28))
        assert 96*p_cap <= 1 << a and (1 << u) > a*k
        assert 31*lower >= 4*32 and lower >= 128*(2*u+4)
        assert (a-(96*p_cap-1).bit_length())*(k//16) >= 3*u+4
        assert 5*lower >= 64*(4*u+7)
    # Two further tests of the finite bound outside the theorem's strip.
    # Use log2 N >= k(log2 n - log2 k), never construct N at these sizes.
    # M=n*k. Check 96*p/n <= 1/4 and every finite probability term < 2^-4.
    for a,b,time_log in [(65536,16,1000), (131072,17,2000)]:
        n,k = 1<<a,1<<b
        lower = k*(a-b)
        p_upper = 5 + (128*n*k)//lower
        h = k//16
        assert 4*96*p_upper <= n
        assert 31*lower > 32*4 and 128*(2*time_log+4) < lower
        assert 3*time_log + 4 < 2*h and 64*(3+4*time_log+4) < 5*lower
        assert (1<<time_log) > k*a
    print("noiseless counting, support covering, exact collision and scale tests:",checked,"triples")


def polynomial_checks():
    cases = 0
    for n in range(1,5):
        D = 1<<n
        all_x = range(D)
        for d in range(1, min(n,3)+1):
            mons = [s for s in all_x if popcount(s) <= d]
            tables = [sum((x & s == s)<<x for x in all_x) for s in mons]
            truth = [0]
            for col in tables:
                truth += [t ^ col for t in truth]
            assert len(set(truth)) == 1 << len(mons)
            assert min(popcount(t) for t in truth[1:]) == 1 << (n-d)
            for truthset in truth:
                signs = [1 - 2*((truthset >> x)&1) for x in all_x]
                bsum = sum(signs)
                db = [sum(signs[x]*signs[x ^ u] for x in all_x) for u in all_x]
                assert sum(db) == bsum**2
                if d == 2:
                    ker = sum(abs(v) == D for v in db)
                    assert all(abs(v) in (0,D) for v in db)
                    assert bsum*bsum <= ker*D
                if d > 1 and bsum:
                    assert 2*D*sum(2*v*D >= bsum**2 for v in db) >= bsum**2
                cases += 1
            if n <= 3:
                # Verify exact coordinates of the derivative on an affine slice.
                r = min(2,n)
                for i in range(r):
                    for prefix in range(1 << r):
                        for mask,table in zip(mons,tables):
                            degree = popcount((mask >> r))
                            for tail in range(1 << (n-r)):
                                x = (tail<<r) | prefix
                                v = ((table >> x) ^ (table >> (x ^ (1<<i)))) & 1
                                if v:
                                    assert (mask >> i) & 1 and degree <= d-1
                                if mask % (1 << r) == 1 << i:
                                    assert v == (tail & (mask>>r) == mask>>r)
    # Approximate tuple moments for all 2- and 3-tuples on 2-variable quadratics.
    n = 2
    signs = [[1-2*((s >> x)&1) for x in range(1<<n)] for s in range(16)]
    beta = F(1,2)
    E = {s for s,v in enumerate(signs) if abs(sum(v)) > beta*4}
    for p in (2,3):
        good = []
        for I in combinations(range(16),p):
            if any(xor_all(J) in E for d in range(1,p+1) for J in combinations(I,d)):
                continue
            val = sum(all(signs[s][x] == y for s in I) for x in range(4) for y in (-1,1))
            assert F(val*(1<<p),8) <= 1 + (1<<p)*beta
            good.append(I)
        for j in range(5):
            weights = [(s*s+7*j*s+j+3)%13 for s in range(16)]
            flats = subspaces(4,p-1)
            bad_lists = [{a ^ b for a in flat for b in E} for flat in flats]
            tail = min(sum(weights[s] for s in range(16) if s not in banned) for banned in bad_lists)
            assert tail**p <= independent_mass(weights, good, p)
    print("polynomial truth tables, distances, derivatives, tuple moments:", cases, "polynomials")


def xor_all(indices):
    out = 0
    for s in indices:
        out ^= s
    return out



def nearest_toward_zero(num, den):
    """Nearest integer to num/den, breaking all half ties toward zero."""
    assert den > 0
    q, r = divmod(abs(num), den)
    magnitude = q + (2*r > den)
    return -magnitude if num < 0 else magnitude


def sq_checks():
    for j in range(32):
        for sign in (-1, 1):
            tie = sign * (2*j + 1)
            assert nearest_toward_zero(tie, 2) == sign*j
            assert nearest_toward_zero(8*tie - sign, 16) == sign*j
            assert nearest_toward_zero(8*tie + sign, 16) == sign*(j+1)
    # A five-positive Walsh test against the constant column gives +2/8.
    assert nearest_toward_zero(4*sum([1]*5 + [-1]*3), 16) == 0

    def window(vals, width):
        return max(sum(x <= y <= x+width for y in vals) for x in vals)

    def vectors(m):
        return [[1-2*parity(i,x) for x in range(8)] for i in range(m)]

    def trial(cols, coeff, denom):
        # Return coefficients of the clipped query, scaled by 8*denom.
        raw = [sum(c*v[x] for c,v in zip(coeff,cols)) for x in range(8)]
        clipped = [min(denom,max(-denom,x)) for x in raw]
        val = [sum(x*y for x,y in zip(clipped,v)) for v in cols]
        residual = sum((x-y)**2 for x,y in zip(raw,clipped))
        assert sum((x-8*c)**2 for x,c in zip(val,coeff)) <= 8*residual
        assert sum(x*x for x in val) <= (8*denom)**2
        return val,residual,sum(x**4 for x in raw)

    for m in (2,4,6,8):
        cols = vectors(m)
        # Paired signs, amplitude 4*tau, with tau=1/512.
        D = 512
        worst = []
        fourth = 0
        for signs in product((-1,1), repeat=m//2):
            coeff = [4*z for e in signs for z in (e,-e)]
            val,loss,f = trial(cols,coeff,D)
            fourth += f
            worst.append(window(val,16))
        assert fourth <= (1 << (m//2))*8*3*(32*m)**2
        assert min(worst)*4 <= 3*m
    # Pair 1024 coordinate signs at tolerance 1/3072. After sign flips,
    # the raw query is S/768 with S a sum of independent fair signs.
    # By symmetry each signed coefficient equals E[S clip(S/768)]/1024.
    m, inv = 1024, 3072
    assert m <= inv**2 // 8192 and (m << 40) > inv**2
    scale = inv // 4
    changed = moment = coefficient = 0
    for j in range(m+1):
        s, weight = m-2*j, comb(m,j)
        clipped = min(scale, max(-scale, s))
        changed += weight * (s-clipped)**2
        moment += weight * s**4
        coefficient += weight * s * clipped
    assert 0 < changed * scale**2 <= moment
    assert moment == (3*m*m-2*m) * 2**m
    assert F(2,inv) <= F(coefficient, m*scale*2**m) < F(4,inv)
    for m in (4,):
        cols = vectors(m)
        # u=(m/A)^(3/10) when tau^(-1)=sqrt(m)*2^(5b).
        for b in (0,1,2,5):
            root = 2
            R = 1 << b
            D = m*root*R**3
            t_inv = root*R**5
            moments = 0
            for signs in product((-1,1),repeat=m):
                val,res,f = trial(cols,[i*s for i,s in enumerate(signs,1)], D)
                moments += f
                if res * R**12 <= 8*D**2*3:
                    assert window(val,F(16*D,t_inv)) <= 1+F(7*m,R**2)
            assert moments*R**12 <= (1<<m)*8*D**4*3
    # Every Boolean Walsh test function, all subsets of candidate characters.
    cols = vectors(8)
    # Remaining tolerance regimes on the eight-point Walsh system.
    # Exact coefficients of a bounded dyadic query separate all columns.
    exact = [sum(F(v[x], 2**i) for i,v in enumerate(cols, 1)) for x in range(8)]
    assert max(map(abs, exact)) <= 1
    assert [sum(a*b for a,b in zip(exact,v))/8 for v in cols] == [
        F(1, 2**i) for i in range(1, 9)]
    for u,v in combinations(cols, 2):
        assert sum(a != b for a,b in zip(u,v)) == 4
        # Largest expectation gap attained by any bounded query.
        gap = F(sum(abs(a-b) for a,b in zip(u,v)), 8)
        assert gap/2 == F(1,2)
        # Candidate test g=u is decisive strictly below this tolerance.
        gap_test = F(sum(a*(a-b) for a,b in zip(u,v)), 8)
        assert gap_test == 1 and 2*F(499, 1000) < gap_test
    buckets = 0
    for y in product((-1,1),repeat=8):
        bvals = [sum(x*z for x,z in zip(col,y)) for col in cols]
        assert sum(x*x for x in bvals) == 64
        for inv in (4,8,32):
            # b_i = x/8 and the grid spacing is 2/inv.
            bins = [nearest_toward_zero(inv*x, 16) for x in bvals]
            for x, c in zip(bvals, bins):
                assert abs(inv*x - 16*c) <= 8
                assert (c == 0) == (abs(inv*x) <= 8)
                if abs(inv*x - 16*c) == 8:
                    assert abs(16*c) < abs(inv*x)
            for mask in range(1,256):
                freq = Counter(c for i,c in enumerate(bins) if mask>>i & 1)
                assert popcount(mask) - freq[0] <= inv**2
                assert max(freq.values())**2 * 64 * inv**2 >= popcount(mask)**3
                buckets += 1
    # Nonvacuous common-answer test. The sign of a quadratic
    # on eight bits has all 256 correlations of magnitude 1/16.
    values = [1 - 2*parity(x >> 4, x & 15) for x in range(256)]
    coeff = [sum(v*(1-2*parity(x,i)) for x,v in enumerate(values))
             for i in range(256)]
    assert set(map(abs, coeff)) == {16}
    for inv in (4, 8, 16, 32):
        bad = sum(nearest_toward_zero(inv*x, 512) != 0 for x in coeff)
        assert bad == (0 if inv <= 16 else 256)
        assert bad <= inv**2
    # A concentrated coefficient can force a deletion even with m > A.
    for inv in (4, 8):
        spectrum = [256] + [0]*255
        removed = sum(nearest_toward_zero(inv*x, 512) != 0 for x in spectrum)
        assert removed == 1 <= inv**2 < len(spectrum)
    print("SQ: signed ties, common answers, clipping, packing and bucket checks:",buckets,"candidate sets with queries")

if __name__ == "__main__":
    start = perf_counter()
    if not __debug__:
        raise RuntimeError("enable Python assertions")
    tiny_exhaustive()
    rank_checks()
    interval_checks()
    level_checks()
    sparse_checks()
    polynomial_checks()
    sq_checks()
    print("PASS, finite checks only, %.3f s" % (perf_counter()-start))
