"""Exact checks of the numerical steps in the paper. Python 3.8 or later, standard library only."""
import random
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, isqrt

random.seed(28)


def second_minimum():
    """The finite comparison for 14 <= d <= 19 at the end of the proof of Theorem 2, and the concave bounds."""
    left = []
    for d in range(14, 20):
        for a in range(5, d + 1):
            if 4 * a >= d + 13:
                continue
            r = d - a
            low = 2 * d * (r - 1)
            up1 = r * (2 * r + 1 + (d + 3) // 2)
            up2 = r * (2 * r + 3 + d % 2) + d * (a - 3)
            if low <= min(up1, up2):
                left.append((d, r, up2 - low))
                two = 2 * min(s - 3 for s in range(d) if 2 * s >= d - 3)
                assert two > up2 - low and d % 2 == 1 and 3 * r > up2 - low
    assert sorted(left) == [(15, 9, 3), (15, 10, 0), (17, 10, 2)]
    for d in range(4, 400):                       # first minimum: H(a) > 0 for all admissible integers a
        for a in range(2, d + 1):
            if 4 * a <= d + 5:
                assert d + a + a * (d - 2 * a) - Q(6 * d * (a - 2), d - 3) > 0
        for s in range(d):                        # the two-sided cost
            hi = 3 * (2 * s >= d - 3)
            assert min(d - s, s + hi) <= (d + 3) // 2
            assert min(d - s, s + hi) <= s + 2 + d % 2
        if d >= 14:
            for r in range(2, d // 2 + 1):
                assert 2 * d * (r - 1) > r * (2 * r + 1 + Q(d + 3, 2))
        if d >= 20:
            for a in range(5, d + 1):
                if 4 * a < d + 13:
                    assert a * (d - 2 * a + 4) - 3 * d > 0
    print("second minimum: left over (d, r, slack) =", sorted(left), "all excluded")


def contact_constants():
    """Every numerical inequality of Sections 5 and 6 at the smallest dimension allowed, for 2 <= k <= 200."""
    for k in range(2, 201):
        d, tau = 2**24 * k**6 * 2**k, Q(1, 128 * k)
        assert Q(1, 2) < 1 - 7 * tau and 1 + 7 * tau < 2 and 2 * tau < 1
        assert (1 + 7 * tau) * Q(3, 4) + 5 * tau < 1
        assert (1 - 7 * tau) / (1 + 7 * tau) >= 1 - 14 * tau
        assert 2 - 2 * tau > 16 * 28 * tau                          # distances exceed twice the radius
        assert (1 - 14 * tau)**(-2 * k) < Q(4, 3)
        assert 4 * Q(3, 16)**2 / (k * (k - 1)) >= 4 * Q(9, 256 * k * k) > tau**2 / k
        assert 24 * k <= 20 * k * k and 8 * k * k + 4 * k <= 10 * k * k
        assert 20 * k**5 / tau**2 <= 2**19 * k**7
        assert 16 * 2**20 * k**6 * 2**k <= d                        # L P(B) <= D/16
        assert Q(1, 3) - Q(1, 16) > Q(1, 4)
        assert 1 - Q((k - 1) * (k - 2), 2 * d) >= Q(1, 2) and k - 2 <= Q(d, 4 * k)
        # n - 2d <= 16 + 128 k n / d gives n <= 4d and then r <= 264k
        assert 4 * (d - 128 * k) >= 2 * d + 16 and 16 + 512 * k <= 2 * 264 * k
        assert d >= 1024 * k * 264 * k
        d = 1024 * k                                               # few labels, r = 1 is the worst case
        assert (1 + Q(1, d - k + 1))**k < 2
        assert (1 + Q(1, d - k + 2))**k * Q(k - 1, d - k + 2) <= Q(2 * k, d)
        assert 1 - Q(k - 1, d) >= Q(3, 4) and 2 * 198 * 2 < 1024
        for s in range(16, 2 * k):
            ell = s // 4
            assert 8 * (ell - 1) >= s and (Q(1, 32) * 2**(8 * (ell - 1)))**8 >= 2**s
            assert 16 * (k - 1) < d - (s + 7)
            assert (1 - Q(s + 7, d - k + 2))**(8 * (k - 1)) * 2**s >= 1
            assert 2**(8 * k - s) > 8**8
    for _ in range(20000):                                         # the interpolation in the charge lemma
        k = random.randint(2, 6)
        H = (1 - Q(14, 128 * k))**-2
        w = [Q(random.randint(0, 8), 8) for _ in range(k)]
        p = q = Q(1)
        for x in w:
            p, q = p * (x + H * (1 - x)), q * x
        assert (p + q) / 2 <= 1 - (1 - min(w)) / 3
    print("constants of Sections 5 and 6 hold for 2 <= k <= 200")


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def rank(rows):
    rows, r = [[Q(x) for x in v] for v in rows], 0
    for c in range(len(rows[0])):
        p = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        for i in range(r + 1, len(rows)):
            f = rows[i][c] / rows[r][c]
            rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def faces(vertices, d):
    """All proper faces, as sets of vertices, from supporting hyperplanes through d vertices."""
    def solve(rows):
        m = [[Q(x) for x in v] + [Q(1)] for v in rows]
        for c in range(d):
            p = next((i for i in range(c, d) if m[i][c]), None)
            if p is None:
                return None
            m[c], m[p] = m[p], m[c]
            m[c] = [x / m[c][c] for x in m[c]]
            for i in range(d):
                if i != c:
                    f = m[i][c]
                    m[i] = [a - f * b for a, b in zip(m[i], m[c])]
        return [r[d] for r in m]
    facets = set()
    for c in combinations(vertices, d):
        y = solve(c)
        if y and all(dot(y, v) <= 1 for v in vertices):
            facets.add(frozenset(v for v in vertices if dot(y, v) == 1))
    out, todo = set(facets), list(facets)
    while todo:
        f = todo.pop()
        for g in facets:
            h = f & g
            if h and h not in out:
                out.add(h)
                todo.append(h)
    return out


def moments():
    """The two bounds on expectations in the lemma on failed tests, computed exactly. A vertex is v/sqrt(N)."""
    def signs(v):
        return {tuple(s * x for s, x in zip(t, v)) for t in product((1, -1), repeat=len(v))}
    e4 = [tuple(2 * (i == j) for j in range(4)) for i in range(4)]
    cases = {
        "cube": (3, 3, {v: Q(3, 4) for v in signs((1, 1, 1))}),
        "octahedron and cube": (3, 4, {**{v: Q(1) for i in range(3) for v in signs(tuple(2 * (i == j) for j in range(3)))},
                                       **{v: Q(0) for v in signs((1, 1, 1))}}),
        "cuboctahedron": (3, 2, {v: Q(1, 2) for v in signs((1, 1, 0)) | signs((1, 0, 1)) | signs((0, 1, 1))}),
        "24-cell": (4, 4, {v: Q(1, 3) for v in signs((1, 1, 1, 1)) | {w for x in e4 for w in signs(x)}}),
        "24-cell, unequal weights": (4, 4, {**{v: Q(1, 7) for v in signs((1, 1, 1, 1))}, **{v: Q(5, 7) for x in e4 for v in signs(x)}}),
        "cross-polytope and a pair": (4, 4, {**{v: Q(1) for x in e4 for v in signs(x)}, (1, 1, 1, 0): Q(0), (-1, -1, -1, 0): Q(0)}),
    }
    for name, (d, N, w) in cases.items():
        for i in range(d):
            for j in range(d):
                assert sum(w[v] * v[i] * v[j] for v in w) == 2 * N * (i == j)       # the frame identity
        P = faces(list(w), d)
        assert all(frozenset([v]) in P for v in w)
        worst1 = worst2 = Q(0)
        neg = {v: tuple(-x for x in v) for v in w}
        pairs = [(u, x, w[u] * w[x] / (4 * d * d)) for u in w for x in w if w[u] and w[x] and x not in (u, neg[u])]
        val = {}
        for v in w:
            for u, x, pr in pairs:
                a, b = Q(dot(u, v), N), Q(dot(x, v), N)
                t = 4 * a * a * b * b
                if 2 * a > 1 and v != u:
                    s = tuple(p - q for p, q in zip(v, u))
                    t += Q(dot(x, s)**2, N * dot(s, s))
                val[v, u, x] = t
            delta = 1 - w[v]
            m = sum(pr * val[v, u, x] for u, x, pr in pairs)
            assert m <= 12 * delta / d**2
            if delta:
                worst1 = max(worst1, m * d * d / delta)
        for F in P:
            k = rank(list(F))
            if 2 <= k:
                delta = max(1 - w[v] for v in F)
                m = sum(pr * max(val[v, u, x] for v in F) for u, x, pr in pairs)
                assert m <= 20 * k * k * delta / d**2
                assert delta >= Q(1, 2) or len(F) < 2 * k
                if delta:
                    worst2 = max(worst2, m * d * d / (delta * k * k))
        print(f"{name}: {len(P)} faces, largest ratios {float(worst1):.3f} of 12 and {float(worst2):.3f} of 20")


def star_examples():
    """Count the faces of the examples with one relation from the balance equation, including ties."""
    for d, k in ((6, 2), (8, 2), (9, 3), (11, 4), (12, 5)):
        for first, rest in ((d - 2, 1), (d - 1, 1), (2 * d - 3, 2)):
            a = [first] + [rest] * d
            total, f = sum(a), 0
            assert 2 * max(a) < total
            for S in combinations(a, k):
                for sg in product((1, -1), repeat=k):
                    f += abs(dot(S, sg)) < total - sum(S)
            assert f == 2**k * comb(d, k) + 2 * comb(d, k - 1)
    print("faces of the equality examples counted for (d, k) = (6,2), (8,2), (9,3), (11,4), (12,5)")


def no_symmetry():
    """Section 7: the binomial identity for simplices, and products of two simplices, where the bound fails."""
    for d in range(2, 40):
        for k in range(1, d + 1):
            assert k * comb(d + 1, k) == (d + 1) * comb(d, k - 1)
    m = 40
    f = [sum(comb(m + 1, i + 1) * comb(m + 1, j - i + 1) for i in range(j + 1)) for j in range(3)]
    bound = Q(f[0], 3) * comb(2 * m, 2)
    assert f[2] < bound
    print(f"product of two {m}-simplices: {f[0]} vertices, {f[2]} polygons, below {float(bound):.0f}")


second_minimum()
contact_constants()
moments()
star_examples()
no_symmetry()
print("all checks passed")
