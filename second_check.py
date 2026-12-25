#!/usr/bin/env python3
"""second_check.py: a second, independent program for the paper "Two groups, two wanted goods: two thirds can always be
satisfied" by Dylan Ireland. It shares no code with verify.py.

Python 3.8 or later, no other packages, exact arithmetic. Needs the file certificates.json in the same folder.
The last line is CONFIRMED, or the program stops with an error.

1. The linear statements of Sections 4 and 6. For each of them certificates.json lists conditions with multipliers. The
   program builds the conditions from their meaning and shows that they contradict the opposite of the statement.
2. A second proof of what Sections 5 and 6 prove, by a finite problem with case trees.
3. Lemmas 3.1 and 3.2 and the theorem, by trying all partitions of small random examples.

How a multiplier list works. Every condition has the form "a sum of weights is >= 0", or "> 0" for a strict one. Multiply each
condition with its number and add up. If no weight is left with a positive coefficient, the sum is <= 0, because weights are
>= 0. If one of the conditions was strict, the sum is also > 0. So the conditions cannot all be true.
"""
import itertools
import json
import os
import random
from fractions import Fraction

THIRD = Fraction(1, 3)


class Weights:
    """Unknown weights of the pairs of some points. A capital letter stands for a set of goods of any size, so it also has
    a weight inside. A form is a dictionary: (color, point, point) -> coefficient."""

    def __init__(self, points):
        self.points = points
        self.pairs = [(x, y) for i, x in enumerate(points) for y in points[i:] if x != y or x.isupper()]

    def inside(self, color, s):
        return {(color,) + p: Fraction(1) for p in self.pairs if p[0] in s and p[1] in s}

    def between(self, color, s, t):
        assert not set(s) & set(t)
        return {(color,) + p: Fraction(1) for p in self.pairs if (p[0] in s and p[1] in t) or (p[0] in t and p[1] in s)}

    def degree(self, color, x, s):
        """Sum of the weights between a good of x and the other goods of s, over all goods of x. Here x is in s."""
        assert x in s
        form = self.between(color, x, [y for y in s if y != x])
        if x.isupper():
            form[color, x, x] = Fraction(2)
        return form


def total(*terms):
    form = {}
    for k, f in terms:
        for p, c in f.items():
            form[p] = form.get(p, 0) + k * c
    return form


# ---------------------------------------------------------------------------------------------------------------- part 1

def conditions(pivots, others):
    """The situation of Section 4. X consists of the pivots and S, Y of others and Z; b is blue, r is red. Constants are
    written as multiples of the total weight of the same color. Returns name -> (form, strict)."""
    w = Weights(list(pivots) + list(others) + ["S", "Z"])
    x_set, y_set = list(pivots) + ["S"], list(others) + ["Z"]
    one, red = w.inside("b", w.points), w.inside("r", w.points)
    c = {"both totals are 1 (+)": (total((1, one), (-1, red)), False),
         "both totals are 1 (-)": (total((-1, one), (1, red)), False),
         "exchanging X and Y does not help": (total((1, w.inside("b", y_set)), (1, w.inside("r", x_set)),
                                                    (-1, w.inside("b", x_set)), (-1, w.inside("r", y_set))), False),
         "b(X) > 1/3": (total((1, w.inside("b", x_set)), (-THIRD, one)), True),
         "b(H) > 1/3": (total((1, w.inside("b", pivots)), (-THIRD, one)), True)}
    for v in x_set:
        c["moving %s does not help" % v] = (total((1, w.between("r", v, y_set)), (-1, w.degree("b", v, x_set))), False)
    for v in y_set:
        c["moving %s does not help" % v] = (total((1, w.between("b", v, x_set)), (-1, w.degree("r", v, y_set))), False)
    for v in pivots:
        rest = [u for u in x_set if u != v]
        c["b(X-%s) <= 1/3" % v] = (total((THIRD, one), (-1, w.inside("b", rest))), False)
        c["r(Y+%s) > 1/3" % v] = (total((1, w.inside("r", y_set + [v])), (-THIRD, red)), True)
        for q in others:
            c["%s is critical for %s" % (q, v)] = (total((1, w.inside("b", rest + [q])), (-THIRD, one)), True)
    return w, one, x_set, y_set, c


def statements():
    """name -> conditions that would all be true if the statement were false"""
    result = {}
    w, one, xs, ys, c = conditions("1234", "")
    result["there are not four pivots"] = c

    w, one, xs, ys, c = conditions("123", "")
    eps = total((1, w.inside("b", xs)), (-THIRD, one))
    t, cross = w.degree("b", "S", xs), w.between("b", xs, ys)
    big_r, rho = w.inside("r", xs), w.inside("r", ys)
    result["t < 2 eps"] = dict(c, opposite=(total((1, t), (-2, eps)), False))
    result["R + t < 2 rho"] = dict(c, opposite=(total((1, big_r), (1, t), (-2, rho)), False))
    for i, j in ("12", "13", "23"):
        d = total((1, w.degree("b", i, xs)), (1, w.degree("b", j, xs)))
        result["d_%s + d_%s > c + 4 eps" % (i, j)] = dict(c, opposite=(total((1, cross), (4, eps), (-1, d)), False))
        result["3(d_%s + d_%s) > 1/3 + 2c + 8 eps" % (i, j)] = dict(c, opposite=(total((THIRD, one), (2, cross), (8, eps), (-3, d)), False))

    for i in "23":
        w, one, xs, ys, c = conditions("123", "wv")
        result["no other good v is critical for " + i] = {k: x for k, x in c.items() if "critical" not in k or k in ("w is critical for 1", "v is critical for " + i)}

    def choice(w, i, z):
        """conditions a_i and b_i of Section 6: (a) or (b) fails for the choice number i. z: the goods Y - w"""
        u, a = {"1": ("1w", "23S"), "2": ("13S", "2w"), "3": ("12S", "3w")}[i]
        one, red = w.inside("b", w.points), w.inside("r", w.points)
        fails_a = total((3, w.inside("b", u)), (2, w.between("b", u, z)), (1, w.inside("b", z)), (-1, one))
        fails_b = total((2, w.inside("r", a)), (1, w.between("r", a, z)), (1, w.inside("r", z)), (-2 * THIRD, red))
        return {"a_" + i: (fails_a, True), "b_" + i: (fails_b, True)}

    def with_w(others):
        w, one, xs, ys, c = conditions("123", others)
        return w, one, {k: x for k, x in c.items() if "critical" not in k or k == "w is critical for 1"}
    w, one, c = with_w("w")
    result["b(1w) < 1/3"] = dict(c, opposite=(total((1, w.inside("b", "1w")), (-THIRD, one)), False))
    not_good = (total((1, w.inside("r", "23SZ")), (-THIRD, w.inside("r", w.points))), True)
    for letter, i, j in (("a", "1", "2"), ("a", "1", "3"), ("a", "2", "3"), ("b", "1", "2"), ("b", "1", "3"), ("b", "2", "3")):
        name = "not both %s_%s and %s_%s" % (letter, i, letter, j)
        result[name] = dict(c)
        for k in (i, j):
            result[name][letter + "_" + k] = choice(w, k, "Z")[letter + "_" + k]
        if name == "not both b_2 and b_3":
            result[name]["({1,w}, rest) is not good"] = not_good
    w, one, c = with_w("wy")
    for i in "23":
        result["not a_%s if b(1wy) > 1/3" % i] = dict(c, **{"b(1wy) > 1/3": (total((1, w.inside("b", "1wy")), (-THIRD, one)), True),
                                                             "a_" + i: choice(w, i, "yZ")["a_" + i]})
    return result


def check_claims(lists):
    wanted = statements()
    assert set(wanted) == set(lists), "statements and lists differ"
    for name, known in wanted.items():
        combination, strict = {}, False
        for condition, number in lists[name]:
            number = Fraction(number)
            assert number > 0
            form, is_strict = known[condition]
            strict = strict or is_strict
            combination = total((1, combination), (number, form))
        assert strict and all(c <= 0 for c in combination.values()), name
    print("%d linear statements of Sections 4 and 6: every list of multipliers gives a contradiction to the opposite" % len(wanted))


# ---------------------------------------------------------------------------------------------------------------- part 2
# Let H be the set of the h pivots, h = 2, 3 or 4, and W the set of all other goods. W is divided into three classes A, B, C such
# that the blue weight between the classes is as large as possible. Only divisions that do not cut a class are used. None of them
# is good, so for every set P of pivots and classes b(P) > 1/3 or r(rest) > 1/3. An inner node of the tree is a set P: first
# comes the subtree for b(P) > 1/3, then the one for r(rest) > 1/3. A leaf lists conditions that contradict each other.

def finite_problem(h, tree):
    pivots, classes = "1234"[:h], "ABC"
    w = Weights(list(pivots + classes))
    everything = pivots + classes
    upper = {"blue": (w.inside("b", everything), 1), "red": (w.inside("r", everything), 1)}       # form <= number
    for x, y in itertools.permutations(classes, 2):                                               # largest cut
        upper["cut " + x + y] = (total((2, w.inside("b", x)), (-1, w.between("b", x, y))), 0)
    for v in pivots:
        others = pivots.replace(v, "")
        upper["move " + v] = (total((1, w.between("b", v, others)), (-1, w.between("r", v, classes))), 0)
        upper["pivot " + v] = (w.inside("b", others), THIRD)
    for x, y in zip(pivots, pivots[1:]):                                                          # names of the pivots
        upper["order " + x + y] = (total((1, w.degree("b", y, pivots)), (-1, w.degree("b", x, pivots))), 0)
    upper["order BC>=AC"] = (total((1, w.between("b", "A", "C")), (-1, w.between("b", "B", "C"))), 0)
    upper["order AC>=AB"] = (total((1, w.between("b", "A", "B")), (-1, w.between("b", "A", "C"))), 0)
    leaves, position, open_paths = 0, 0, [["b(%s)" % pivots]]
    while open_paths:
        path = open_paths.pop()
        node = tree[position]
        position += 1
        if isinstance(node, str):
            assert "".join(x for x in everything if x in node) == node
            rest = "".join(x for x in everything if x not in node)
            open_paths += [path + ["r(%s)" % rest], path + ["b(%s)" % node]]
            continue
        leaves += 1
        combination, heavy, right = {}, Fraction(0), Fraction(0)
        for name, number in node.items():
            number = Fraction(number)
            assert number >= 0
            if name in upper:
                form, bound = upper[name]
                combination = total((1, combination), (-number, form))
                right += number * bound
            else:
                assert name in path, name
                combination = total((1, combination), (number, w.inside(name[0], name[2:-1])))
                heavy += number
        # sum of number * (weight of a set) <= right, but every one of these sets has weight > 1/3
        assert heavy > 0 and all(c <= 0 for c in combination.values()) and right <= heavy / 3
    assert position == len(tree)
    print("finite problem with %d pivots: all %d leaves of the tree are contradictions" % (h, leaves))


# ---------------------------------------------------------------------------------------------------------------- part 3

def lemmas(runs, rng):
    """There is a partition into k sets with b(M_i) + m(M_i) <= L, for the smallest L that the lemmas allow."""
    equal = 0
    for _ in range(runs):
        n, k = rng.choice([(2, 2), (3, 2), (4, 2), (5, 2), (6, 2), (7, 2), (4, 3), (5, 3), (6, 3), (5, 4)])
        top, zero = rng.choice([1, 2, 5, 30]), rng.random()
        m = [0 if rng.random() < zero else rng.randint(0, top) for _ in range(n)]
        b = {p: 0 if rng.random() < zero else rng.randint(0, top) for p in itertools.combinations(range(n), 2)}
        limit = max(Fraction(max(m)), Fraction(sum(b.values()) + 2 * sum(m), k + 1))
        best = None
        for tail in itertools.product(range(k), repeat=n - 1):
            part = (0,) + tail
            loads = [0] * k
            for v in range(n):
                loads[part[v]] += m[v]
            for (x, y), c in b.items():
                if part[x] == part[y]:
                    loads[part[x]] += c
            if best is None or max(loads) < best:
                best = max(loads)
        assert best <= limit, (m, b, k)
        equal += best == limit
    print("Lemmas 3.1 and 3.2: %d random cases, all partitions tried; the limit is reached exactly in %d of them" % (runs, equal))


def theorem(climbs, rng):
    """Looks for a counterexample by changing the numbers of agents step by step, for 3 to 8 goods."""
    def losses(w, n):
        inside = [0] * (1 << n)
        for s in range(1, 1 << n):
            v = s.bit_length() - 1
            q = s ^ (1 << v)
            value, row = inside[q], w[v]
            while q:
                u = q.bit_length() - 1
                value += row[u]
                q ^= 1 << u
            inside[s] = value
        return inside

    def value(red, blue, n):
        a, c = losses(red, n), losses(blue, n)
        n1, n2, full = a[-1], c[-1], (1 << n) - 1
        if not n1 or not n2:
            return Fraction(0)
        return Fraction(min(max(c[p] * n1, a[full ^ p] * n2) for p in range(full + 1)), n1 * n2)
    top, tested, third = Fraction(0), 0, 0
    for _ in range(climbs):
        n = rng.randint(3, 8)
        w = [[[0] * n for _ in range(n)] for _ in range(2)]
        for table in w:
            for _ in range(rng.randint(3, 14)):
                x, y = rng.sample(range(n), 2)
                table[x][y] += 1
                table[y][x] += 1
        now, idle = value(w[0], w[1], n), 0
        while idle < 40:
            table, (x, y), step = rng.choice(w), rng.sample(range(n), 2), rng.choice([-2, -1, 1, 2])
            old = table[x][y]
            table[x][y] = table[y][x] = max(0, old + step)
            new = value(w[0], w[1], n)
            tested += 1
            assert new <= THIRD, "counterexample"
            if new >= now:
                idle = 0 if new > now else idle + 1
                now = new
            else:
                table[x][y] = table[y][x] = old
                idle += 1
        top = max(top, now)
        third += now == THIRD
    print("theorem: %d instances with 3 to 8 goods in %d searches, all divisions tried; the largest unavoidable loss is %s, reached in %d searches" % (tested, climbs, top, third))


if __name__ == "__main__":
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificates.json")) as f:
        data = json.load(f)
    check_claims(data["claims"])
    for h in (2, 3, 4):
        finite_problem(h, data["trees"][str(h)])
    rng = random.Random(1709)
    lemmas(6000, rng)
    theorem(2000, rng)
    print("CONFIRMED")
