#!/usr/bin/env python3
"""verify.py: checks for the paper "Two groups, two wanted goods: two thirds can always be satisfied" by Dylan Ireland.

Python 3.8 or later, no other packages, whole numbers only. The last line is CONFIRMED, or the program stops with an error.

1. The two examples of the introduction, by trying all divisions.
2. The theorem for small groups: all wishes of up to 6 agents for 4 goods and of up to 5 agents for 5 goods, for both groups.
3. The proof as an algorithm (Section 7): it is run on many instances, among them instances that are made so that the first
   division of the proof is not good enough. Every inequality that the proof claims on the way is tested, and the result is
   compared with the definition.
"""
import itertools
import random

# ---------------------------------------------------------------------------------------------------------------- part 1

NORTH = [("atlas", "drum"), ("atlas", "easel"), ("bike", "chess"), ("bike", "easel"), ("chess", "drum")]
SOUTH = [("atlas", "bike"), ("atlas", "chess"), ("bike", "drum"), ("chess", "easel"), ("drum", "easel")]


def with_nothing(agents, goods):
    """Number of agents whose group does not get any of the two goods they named, if it gets the set goods."""
    return sum(1 for x, y in agents if x not in goods and y not in goods)


def divisions(things):
    for k in range(len(things) + 1):
        for first in itertools.combinations(things, k):
            yield set(first), set(things) - set(first)


def examples():
    things = ["atlas", "bike", "chess", "drum", "easel"]
    first, second = {"atlas", "bike"}, {"chess", "drum", "easel"}
    assert with_nothing(NORTH, first) == 1 and with_nothing(SOUTH, second) == 1
    losses = [(with_nothing(NORTH, p), with_nothing(SOUTH, q)) for p, q in divisions(things)]
    good = [x for x in losses if max(x) <= 1]
    assert good and all(x == (1, 1) for x in good)
    print("example 1: %d of %d divisions leave at most one tenant of each flat with nothing, none is better" % (len(good), len(losses)))
    three = ["atlas", "bike", "chess"]
    wishes = list(itertools.combinations(three, 2))
    assert all(max(with_nothing(wishes, p), with_nothing(wishes, q)) >= 1 for p, q in divisions(three))
    print("example 2: with three goods and three agents in each group every division leaves an agent with nothing")


# ---------------------------------------------------------------------------------------------------------------- part 2

def small_groups(goods, most):
    """All groups of 1 to most agents, every multiset of pairs; for two groups there is always a division that leaves
    at most a third of the agents of each group with nothing. A division is a number, bit i says that good i is in P."""
    pairs = list(itertools.combinations(range(goods), 2))
    inside = [[p for p, (x, y) in enumerate(pairs) if s >> x & 1 and s >> y & 1] for s in range(1 << goods)]
    everything = (1 << goods) - 1
    first, second, groups = set(), set(), 0
    for n in range(1, most + 1):
        for wishes in itertools.combinations_with_replacement(range(len(pairs)), n):
            groups += 1
            count = [0] * len(pairs)
            for p in wishes:
                count[p] += 1
            light = [3 * sum(count[p] for p in inside[s]) <= n for s in range(1 << goods)]
            # the first group loses the pairs inside Q, the second group the pairs inside P
            first.add(sum(1 << s for s in range(1 << goods) if light[everything ^ s]))
            second.add(sum(1 << s for s in range(1 << goods) if light[s]))
    for a in first:
        for c in second:
            assert a & c, "no division for two small groups"
    print("%d goods, all %d groups with at most %d agents, all pairs of groups: there is always a division" % (goods, groups, most))


# ---------------------------------------------------------------------------------------------------------------- part 3
# A weight is a symmetric table of whole numbers, w[x][y] agents want x and y. n is the number of agents.

def inside(w, s):
    s = list(s)
    return sum(w[s[i]][s[j]] for i in range(len(s)) for j in range(i))


def between(w, s, t):
    return sum(w[x][y] for x in s for y in t)


def at(w, v, s):
    return sum(w[v][x] for x in s if x != v)


count = {}


def seen(name):
    count[name] = count.get(name, 0) + 1


class Instance:
    def __init__(self, red, n1, blue, n2):
        self.goods = frozenset(range(len(red)))
        self.r, self.n1, self.b, self.n2 = red, n1, blue, n2
        assert inside(red, self.goods) == n1 and inside(blue, self.goods) == n2

    def good(self, p):
        """The first group gets p, the second group the rest."""
        return 3 * inside(self.b, p) <= self.n2 and 3 * inside(self.r, self.goods - p) <= self.n1

    def exchanged(self):
        return Instance(self.b, self.n2, self.r, self.n1)


def minimal(t, enough):
    """A subset of t, minimal for inclusion, with the property enough (which passes from a set to every larger set)."""
    assert enough(t)
    for u in sorted(t):
        if enough(t - {u}):
            t = t - {u}
    return t


def two_parts(b, m, limit, points):
    """Lemma 3.1. b: weight, m: number for every point. All numbers and the limit L are multiplied by 3."""
    def g(s):
        return 3 * (inside(b, s) + sum(m[w] for w in s))
    assert all(3 * m[w] <= limit for w in points) and 3 * (inside(b, points) + 2 * sum(m[w] for w in points)) <= 3 * limit
    if len(points) <= 1:
        return [frozenset(points), frozenset()]
    u1, u2 = max(itertools.combinations(sorted(points), 2), key=lambda p: m[p[0]] + m[p[1]] + b[p[0]][p[1]])
    a, d = frozenset([u1]), frozenset(points) - {u1}
    moved = True
    while moved:                                  # no single point can be moved with a gain
        moved = False
        for u in sorted(points):
            if u in (u1, u2):
                continue
            own, other = (a, d) if u in a else (d, a)
            if at(b, u, own) > at(b, u, other):
                own, other = own - {u}, other | {u}
                a, d = (own, other) if u1 in own else (other, own)
                moved = True
    if g(d) > limit:
        a, d, u1, u2 = d, a, u2, u1
    if g(a) <= limit:
        return [a, d]
    seen("Lemma 3.1, points are moved")
    q = g(a) - limit
    t = minimal(a - {u1}, lambda s: g(a) - g(a - s) >= q)
    assert g(a - t) <= limit and g(d | t) <= limit, "Lemma 3.1"
    return [a - t, d | t]


def parts(b, m, limit, points, k):
    """Lemma 3.2: at most k sets, the others are empty."""
    points, sets = frozenset(points), []

    def cost(s):
        return 3 * (inside(b, s) + 2 * sum(m[w] for w in s))
    whole = cost(points)
    while k > 2:
        q = whole - k * limit
        assert q <= limit
        if q > 0:
            t = minimal(points, lambda s: whole - cost(points - s) >= q)
            assert 3 * (inside(b, t) + sum(m[w] for w in t)) <= limit, "Lemma 3.2"
            seen("Lemma 3.2, more than two parts")
            sets.append(t)
            points -= t
            whole = cost(points)
        k -= 1
    return sets + two_parts(b, m, limit, points)


def criterion(z, a, u, m, k):
    """Proposition 3.3 with N = k: a good set for the first group, or the letter of the condition that fails."""
    b, r = z.b, z.r
    assert a | u | m == z.goods and len(a) + len(u) + len(m) == len(z.goods)
    if 3 * inside(b, u) > z.n2 or any(3 * inside(b, u | {w}) > z.n2 for w in m):
        return "p"
    if 3 * ((k + 1) * inside(b, u) + 2 * between(b, u, m) + inside(b, m)) > (k + 1) * z.n2:
        return "a"
    if 3 * (k * inside(r, a) + (k - 1) * (between(r, a, m) + inside(r, m))) > k * z.n1:
        return "b"
    extra = {w: at(b, w, u) for w in m}
    for part in parts(b, extra, z.n2 - 3 * inside(b, u), m, k):
        if z.good(u | part):
            return u | part
    raise AssertionError("Proposition 3.3")


def divide(z, start):
    """Follows the proof. start: the set X with which the search of Section 4 begins."""
    n1, n2, v = z.n1, z.n2, z.goods

    def loss(p):                                  # n1 n2 (b(P) + r(Q))
        return n1 * inside(z.b, p) + n2 * inside(z.r, v - p)
    x, steps, better = frozenset(start), 0, True
    while better:
        better = False
        for p in [x ^ {g} for g in sorted(v)] + [v - x]:
            if loss(p) < loss(x):
                x, steps, better = p, steps + 1, True
                break
    assert steps <= 2 * n1 * n2
    if z.good(x) or z.good(v - x):
        seen("Section 4, (X,Y) or (Y,X) is good")
        return x if z.good(x) else v - x
    if 3 * inside(z.b, x) <= n2:
        return v - divide(z.exchanged(), v - x)
    r, b, y = z.r, z.b, v - x
    big_r, rho, c, bx, by = inside(r, x), inside(r, y), between(b, x, y), inside(b, x), inside(b, y)
    # Section 4: b(X) = 1/3 + eps; everything is multiplied by 3 n1 n2
    third, eps = n1 * n2, 3 * n1 * bx - n1 * n2
    rr, pp, cc, yy = 3 * n2 * big_r, 3 * n2 * rho, 3 * n1 * c, 3 * n1 * by
    assert eps > 0 and all(n2 * at(r, g, y) >= n1 * at(b, g, x) for g in x) and all(n1 * at(b, w, x) >= n2 * at(r, w, y) for w in y)
    assert yy > third and 2 * pp <= cc <= third - 2 * eps + rr - pp and 3 * pp < third + rr
    h = frozenset(g for g in x if 3 * inside(b, x - {g}) <= n2)
    if 3 * inside(b, h) <= n2:
        t = minimal(x - h, lambda s: 3 * inside(b, x - s) <= n2)
        assert len(t) >= 2 and z.good(x - t), "Lemma 4.1"
        seen("Lemma 4.1")
        return x - t
    for g in h:
        if z.good(x - {g}):
            seen("Section 4, one pivot is moved")
            return x - {g}
    assert len(h) in (2, 3), "number of pivots"
    if len(h) == 2:
        g1, g2 = h
        w = v - h
        if at(b, g1, w) > at(b, g2, w):
            g1, g2 = g2, g1
        p = criterion(z, frozenset([g2]), frozenset([g1]), w, 2)
        assert not isinstance(p, str), "Section 5"
        seen("Section 5, two pivots")
        return p
    s = x - h
    t = 3 * n1 * sum(at(b, g, x) for g in s)
    d = {g: 3 * n1 * at(b, g, x) for g in h}
    assert t < 2 * eps and rr + t < 2 * pp and all(d[i] + d[j] > cc + 4 * eps and d[i] + d[j] > third for i, j in itertools.combinations(h, 2))
    critical = [(g, w) for g in sorted(h) for w in sorted(y) if 3 * inside(b, (x - {g}) | {w}) > n2]
    if not critical:
        for g in sorted(h):
            excess = 3 * inside(r, y | {g}) - n1    # 3 n1 x_v
            assert 0 < excess <= n1
            k = n1 // excess + 1
            assert 2 <= k <= n1 + 1 and (k - 1) * excess <= n1 < k * excess
            p = criterion(z, frozenset([g]), x - {g}, y, k)
            assert p == "a" or not isinstance(p, str)
            if not isinstance(p, str):
                seen("Section 6, no critical good")
                return p
        raise AssertionError("Section 6, no critical good")
    one, w = critical[0]
    rest = y - {w}
    others = sorted(h - {one})
    assert all(q == w for g, q in critical if g != one), "another critical good"
    assert 3 * b[one][w] < n2
    assert 3 * n2 * (rho + inside(r, rest)) <= 3 * n1 * between(b, x, rest) < cc + eps - d[one] - 3 * n1 * b[one][w]
    seen("Section 6, a critical good")
    u_sets = {one: frozenset([one, w])}
    u_sets.update((g, x - {g}) for g in others)
    a_sets = {one: x - {one}}
    a_sets.update((g, frozenset([g, w])) for g in others)
    fails_a = {g: 3 * (3 * inside(b, u_sets[g]) + 2 * between(b, u_sets[g], rest) + inside(b, rest)) > 3 * n2 for g in h}
    fails_b = {g: 3 * (2 * inside(r, a_sets[g]) + between(r, a_sets[g], rest) + inside(r, rest)) > 2 * n1 for g in h}
    g2, g3 = others
    if fails_b[g2] and fails_b[g3]:
        seen("Section 6, b_2 and b_3")
        assert z.good(frozenset([one, w])), "b_2 and b_3"
    assert not (fails_a[g2] and fails_a[g3]), "a_2 and a_3"
    for g in others:
        assert not (fails_a[one] and fails_a[g]), "a_1 and a_i"
        assert not (fails_b[one] and fails_b[g]), "b_1 and b_i"
        assert not fails_a[g] or all(3 * inside(b, {one, w, q}) <= n2 for q in rest), "last part of Lemma 6.1"
    if z.good(frozenset([one, w])):
        return frozenset([one, w])
    for g in (one, g2, g3):
        p = criterion(z, a_sets[g], u_sets[g], rest, 2)
        if not isinstance(p, str):
            seen("Section 6, choice %d" % (1 if g == one else 2))
            return p
    raise AssertionError("Section 6, all three choices fail")


def table(n):
    return [[0] * n for _ in range(n)]


def add(w, x, y, k):
    if k > 0 and x != y:
        w[x][y] += k
        w[y][x] += k


def spread(rng, w, pairs, amount, uneven):
    """Distributes about amount agents over the pairs, at random; the larger uneven, the more on a few pairs."""
    if pairs and amount > 0:
        shares = [rng.random() ** uneven for _ in pairs]
        total = sum(shares) or 1
        for (p, q), a in zip(pairs, shares):
            add(w, p, q, int(round(amount * a / total)))


def finish(rng, red, blue, x_set):
    """New names for the goods, and with probability 1/2 the groups are exchanged."""
    n = len(red)
    order = list(range(n))
    rng.shuffle(order)
    red2, blue2 = table(n), table(n)
    for p in range(n):
        for q in range(n):
            red2[order[p]][order[q]], blue2[order[p]][order[q]] = red[p][q], blue[p][q]
    start = frozenset(order[g] for g in x_set)
    z = Instance(red2, inside(red, range(n)), blue2, inside(blue, range(n)))
    return (z, start) if rng.random() < 0.5 else (z.exchanged(), z.goods - start)


def planted(rng):
    """An instance for which (X,Y) tends to be not good, with two or three pivots."""
    pivots, s, y, unit = rng.choice([2, 3]), rng.choice([0, 0, 1, 2]), rng.randint(2, 6), rng.choice([60, 200, 1000])
    n = pivots + s + y
    x_set, y_set = range(pivots + s), range(pivots + s, n)
    red, blue = table(n), table(n)
    inner, cross = rng.uniform(0.334, 0.40 if pivots == 3 else 0.5), rng.uniform(0, 0.3)
    loop = rng.uniform(0, 0.6) * cross
    spread(rng, blue, list(itertools.combinations(range(pivots), 2)), unit * inner, rng.choice([0, 1, 6]))
    spread(rng, blue, [(g, h) for g in range(pivots, pivots + s) for h in range(g)], unit * rng.uniform(0, 0.01), 1)
    spread(rng, blue, [(g, w) for g in x_set for w in y_set], unit * cross, rng.choice([0, 1, 8]))
    spread(rng, blue, list(itertools.combinations(y_set, 2)), unit * (1 - inner - cross), rng.choice([0, 1, 4]))
    spread(rng, red, list(itertools.combinations(y_set, 2)), unit * loop, rng.choice([0, 1, 8]))
    spread(rng, red, list(itertools.combinations(range(pivots), 2)), unit * rng.choice([0, 0, 0.02]), 1)
    spread(rng, red, [(g, w) for g in range(pivots, pivots + s) for w in y_set], unit * rng.uniform(0, 0.03), 1)
    for g in range(pivots):
        spread(rng, red, [(g, w) for w in y_set], unit * (1 - loop) * rng.uniform(0.9, 1.1) / pivots, rng.choice([0, 1, 5]))
    return finish(rng, red, blue, x_set)


def planted_critical(rng):
    """Three pivots 0, 1, 2 and a good w = 3 that tends to be critical for pivot 0."""
    s, z, unit = rng.choice([0, 0, 1]), rng.randint(1, 4), rng.choice([300, 1000, 5000])
    w, n = 3, 4 + s + z
    extra, rest = list(range(4, 4 + s)), list(range(4 + s, n))
    x_set, y_set = [0, 1, 2] + extra, [w] + rest
    red, blue = table(n), table(n)
    weight, heavy = rng.uniform(0.334, 0.35), rng.uniform(0.2, 0.333)
    loose = weight - heavy
    spread(rng, blue, [(1, 2)], unit * heavy, 0)
    spread(rng, blue, [(0, 1), (0, 2)], unit * loose, 1)
    spread(rng, blue, [(g, h) for g in extra for h in (0, 1, 2)], unit * rng.uniform(0, 0.005), 1)
    at_w, more = max(0, loose - weight + 1 / 3) + rng.uniform(0, 0.12), rng.uniform(0, 0.08)
    spread(rng, blue, [(w, g) for g in [1, 2] + extra], unit * at_w, rng.choice([1, 6]))
    spread(rng, blue, [(0, w)], unit * rng.choice([0, rng.uniform(0, 0.05)]), 0)
    spread(rng, blue, [(g, q) for g in x_set for q in rest], unit * more, rng.choice([0, 1, 6]))
    rho = rng.uniform(0, 0.5) * (at_w + more)
    spread(rng, red, [(w, q) for q in rest], unit * rho * rng.choice([1, 0.5]), rng.choice([0, 1, 6]))
    spread(rng, red, list(itertools.combinations(rest, 2)), unit * rho * rng.choice([0, 0.5]), 1)
    spread(rng, blue, list(itertools.combinations(y_set, 2)), unit * (1 - weight - at_w - more), rng.choice([0, 1, 4]))
    for g, need in ((0, 1 / 3 - rho), (1, heavy + loose / 2), (2, heavy + loose / 2)):
        spread(rng, red, [(g, q) for q in y_set], unit * (max(need, 1 / 3 - rho) + rng.uniform(0, 0.02)), rng.choice([0, 1, 5]))
    return finish(rng, red, blue, x_set)


def scattered(rng):
    n = rng.randint(3, 8)
    red, blue = table(n), table(n)
    for w in (red, blue):
        for _ in range(rng.randint(1, 12)):
            p, q = rng.sample(range(n), 2)
            add(w, p, q, 1)
    return Instance(red, inside(red, range(n)), blue, inside(blue, range(n))), frozenset(range(n))


def lemmas(runs):
    """Lemmas 3.1 and 3.2 with the smallest limit that they allow (all numbers are multiplied by 3)."""
    rng = random.Random(3)
    for _ in range(runs):
        n, k, top = rng.randint(1, 8), rng.randint(2, 6), rng.choice([1, 3, 20])
        b, zero = table(n), rng.random()
        for p, q in itertools.combinations(range(n), 2):
            add(b, p, q, 0 if rng.random() < zero else rng.randint(0, top))
        m = {w: 0 if rng.random() < zero else rng.randint(0, top) for w in range(n)}
        whole = 3 * (inside(b, range(n)) + 2 * sum(m.values()))
        limit = max(3 * max(m.values()), -(-whole // (k + 1)))
        sets = parts(b, m, limit, range(n), k)
        assert len(sets) <= k and sum(len(s) for s in sets) == n and set().union(*sets) == set(range(n))
        assert all(3 * (inside(b, s) + sum(m[w] for w in s)) <= limit for s in sets)
    print("Lemmas 3.1 and 3.2: %d random cases with the smallest possible limit" % runs)


def algorithm(runs):
    rng = random.Random(20261224)
    for k in range(runs):
        z, start = (scattered, planted, planted_critical, planted_critical)[k % 4](rng)
        p = divide(z, start)
        assert z.good(p), "the result is not good"
    for name in sorted(count):
        print("  %-42s %6d times" % (name, count[name]))
    for name in ("Lemma 3.1, points are moved", "Lemma 3.2, more than two parts", "Section 5, two pivots", "Section 6, no critical good", "Section 6, a critical good"):
        assert count.get(name, 0) >= 100, "this part of the proof was not tested: " + name
    print("the proof as an algorithm: %d instances, always a division that leaves at most a third of each group with nothing" % runs)


if __name__ == "__main__":
    examples()
    small_groups(4, 6)
    small_groups(5, 5)
    lemmas(20000)
    algorithm(40000)
    print("CONFIRMED")
