"""Exact tests of Section 6 (few labels beyond a basis) for spaces of relations of dimension one and two.
Python 3.8 or later, standard library only.

A relation space of dimension two is the row space of a 2 x p integer matrix. All functions in the argument are
linear between consecutive directions in which some coordinate vanishes, so the maximum of a ratio, and the sign of a
difference, over the whole space can be read off from finitely many directions."""
import random
from fractions import Fraction as Q
from itertools import combinations
from math import comb

random.seed(1228)
seen = {}


def note(name, n=1):
    seen[name] = seen.get(name, 0) + n


def directions(cols):
    """Rays, up to sign, on which some coordinate vanishes, and one ray between any two neighbours."""
    rays = {}
    for a, b in cols:
        if (a, b) != (0, 0):
            x, y = -b, a
            if x < 0 or (x == 0 and y < 0):
                x, y = -x, -y
            rays[Q(y, x) if x else None] = (x, y)
    order = [rays[s] for s in sorted((s for s in rays if s is not None))] + ([rays[None]] if None in rays else [])
    if len(order) < 2:
        return order + [(1, 0), (0, 1)]
    out = []
    for i, u in enumerate(order):
        v = order[(i + 1) % len(order)]
        if i + 1 == len(order):
            v = (-v[0], -v[1])
        out += [u, (u[0] + v[0], u[1] + v[1])]
    return out


def vectors(cols):
    return [h for h in ([a * x + b * y for a, b in cols] for x, y in directions(cols)) if any(h)]


def mass(h, S):
    return sum(abs(h[i]) for i in S)


def alpha(H, i, R):
    return max((Q(abs(h[i]), mass(h, R)) for h in H if mass(h, R)), default=Q(0))


def simplex(H, S):
    return all(2 * mass(h, S) < mass(h, range(len(h))) for h in H)


def best_basis(cols, R):
    """Coordinates in R whose functionals form a basis of their span with largest determinant."""
    R = [i for i in sorted(R) if cols[i] != (0, 0)]
    if not R:
        return set()
    det = lambda i, j: abs(cols[i][0] * cols[j][1] - cols[i][1] * cols[j][0])
    i, j = max(combinations(R, 2), key=lambda e: det(*e), default=(R[0], R[0]))
    return {i, j} if det(i, j) else {max(R, key=lambda e: abs(cols[e][0]) + abs(cols[e][1]))}


def run(cols, k, s0, limit):
    p = len(cols)
    rk = 2 if any(a * d != b * c for a, b in cols for c, d in cols) else 1
    H = vectors(cols)
    full = range(p)
    if any(2 * abs(x) >= mass(h, full) for h in H for x in h):
        return                                        # some label is not a pair of vertices
    note("relation spaces")
    al = [alpha(H, i, full) for i in full]
    assert sum(al) <= rk
    C0 = {i for i in full if al[i] > Q(1, 6)}
    assert len(C0) <= 6 * rk
    layers, R = [None], [set(full) - C0]
    for j in range(2 * k):
        L = best_basis(cols, R[-1])
        layers.append(L)
        R.append(R[-1] - L)
        assert all(mass(h, L) >= max((abs(h[i]) for i in R[-2]), default=0) for h in H)
    wit = [None] + [{i for i in full if any(8 * abs(h[i]) > 4 * mass(h, full) - mass(h, R[j]) for h in H)}
                    for j in range(1, 2 * k + 1)]
    assert all(wit[j + 1] <= wit[j] for j in range(1, 2 * k)) and wit[1] <= C0
    B = wit[s0]
    last = {i: max(j for j in range(1, 2 * k + 1) if i in wit[j]) for i in B}
    g = {i: next(h for h in H if 8 * abs(h[i]) > 4 * mass(h, full) - mass(h, R[last[i]])) for i in B}
    assert len(B) <= rk
    I = [i for i in full if i not in B]
    t = rk - len(B)
    # the subspace of relations that vanish on B
    if t == rk:
        E = H
    elif t == 0:
        E = []
    else:
        a, b = next(cols[i] for i in B if cols[i] != (0, 0))
        E = [[c * -b + d * a for c, d in cols]]
        assert all(E[0][i] == 0 for i in B)
    beta = [max((Q(abs(e[i]), mass(e, full)) for e in E), default=Q(0)) for i in full]
    assert sum(beta) <= t and all(x <= y for x, y in zip(beta, al))
    RR, C = R[s0], set(full) - R[s0]
    al2 = {i: alpha(H, i, RR) for i in RR}
    subsets = list(combinations(I, k)) if comb(len(I), k) <= limit else [tuple(random.sample(I, k)) for _ in range(limit)]
    fails = 0
    for S in subsets:
        A = set(S) - C0
        regular = all(2 * mass(g[i], R[0] - A) >= mass(g[i], R[last[i]]) for i in B)
        assert regular or any(last[i] < 2 * k for i in B)
        good = simplex(H, S)
        if regular:
            note("regular sets")
            if sum(beta[i] for i in S) < Q(1, 3):
                assert good
                note("regular sets that give faces by the restricted relations")
            fails += not good
        big = [i for i in S if beta[i] > Q(1, 6)]
        if big and all(j in RR for j in S if j != big[0]) and sum(al2[j] for j in S if j != big[0]) < Q(1, 8):
            assert good
    if len(subsets) == comb(len(I), k):
        assert fails <= (18 * t * t + 6 * t * 30 * rk) * comb(len(I) - 2, k - 2)
    for i in B:
        s = last[i]
        note("last stage 2k" if s == 2 * k else "last stage below 2k")
        if s == 2 * k:
            continue
        a3 = sorted((alpha(H, j, R[s + 1]), j) for j in R[s + 1])
        if len(a3) >= k - 1:
            for T in [a3[:k - 1]] + [random.sample(a3, k - 1) for _ in range(30)]:
                if sum(x for x, _ in T) < Q(1, 8):
                    assert simplex(H, [i] + [j for _, j in T])
                    note("replacement sets")


def sample(k, p, heavy, tight):
    """Mostly small random columns, and a few columns that nearly dominate one relation each."""
    cols = [(random.randint(-3, 3), random.randint(-3, 3)) for _ in range(p)]
    if random.random() < .3:
        cols = [(a, 0) if i % 2 else (0, b) for i, (a, b) in enumerate(cols)]
    for i in range(heavy):
        other = sum(abs(c[i]) for c in cols[2:])
        cols[i] = ((other - tight, 0), (0, other - tight))[i] if other > tight else cols[i]
    return cols


for _ in range(500):
    k = random.choice((2, 2, 3))
    run(sample(k, random.randint(4 * k + 4, 4 * k + 10), random.randint(0, 2), random.randint(1, 9)), k, random.choice((1, 2, 2 * k)), 900)
for _ in range(60):
    run(sample(2, random.randint(50, 70), random.randint(1, 2), random.randint(1, 30)), 2, random.choice((1, 2)), 300)
for name in sorted(seen):
    print(f"{name}: {seen[name]}")
assert seen["last stage below 2k"] > 50 and seen["replacement sets"] > 100
print("all checks passed")
