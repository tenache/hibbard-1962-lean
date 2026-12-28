#!/usr/bin/env python3
"""Independent brute-force check of the formulas in Hibbard (1962).

Runs over all orderings of 1..n for small n, with exact arithmetic. It does not
use the Lean code. Usage: python3 scripts/brute_force.py [max_n]   (default 7)
"""
import math
import sys
from collections import Counter
from fractions import Fraction as F
from itertools import permutations

fact = math.factorial


def insert(t, x):
    if t is None:
        return (None, x, None)
    l, y, r = t
    return (insert(l, x), y, r) if x < y else (l, y, insert(r, x))


def tree(seq):
    t = None
    for x in seq:
        t = insert(t, x)
    return t


def pop_min(t):
    l, x, r = t
    if l is None:
        return x, r
    m, l2 = pop_min(l)
    return m, (l2, x, r)


def delete(t, y):
    l, x, r = t
    if y < x:
        return (delete(l, y), x, r)
    if y > x:
        return (l, x, delete(r, y))
    if r is None:
        return l
    m, r2 = pop_min(r)
    return (l, m, r2)


def size(t):
    return 0 if t is None else size(t[0]) + 1 + size(t[2])


def open_sum(t):
    return 0 if t is None else open_sum(t[0]) + open_sum(t[2]) + size(t) + 1


def internal_sum(t):
    return 0 if t is None else internal_sum(t[0]) + internal_sum(t[2]) + size(t)


def left_length(t):
    return 0 if t is None else 1 + left_length(t[0])


def deletion_path(t, y):
    l, x, r = t
    if y < x:
        return 1 + deletion_path(l, y)
    if y > x:
        return 1 + deletion_path(r, y)
    return 1 + left_length(r)


def shape(t):
    return None if t is None else (shape(t[0]), shape(t[2]))


def d(p, y):
    """The sequence d(P, y) of the proof of Theorem 2."""
    p, j = list(p), p.index(y)
    larger = [w for w in p if w > y]
    if not larger or j > p.index(min(larger)):
        return p[:j] + p[j + 1:]
    s = min(larger)
    p[j] = s
    k = max(i for i, w in enumerate(p) if w == s)
    return p[:k] + p[k + 1:]


def ranks(p):
    s = sorted(p)
    return tuple(s.index(x) + 1 for x in p)


def algol_sort(seq):
    """The ALGOL 60 procedure P(a, n) of Section 2.2, label by label.
    Returns (sorted list, comparisons, largest number of table entries)."""
    n = len(seq)
    a = [None] + list(seq)
    table, comps, deepest = [], 0, 0
    e, h = 1, n
    while True:
        if e < h:
            dd, i, j = a[e], e, h
            at = "E"
            while at != "D":
                comps += 1
                if at == "E":
                    if a[j] < dd:
                        a[i] = a[j]
                        i += 1
                        at = "D" if i == j else "F"
                    else:
                        j -= 1
                        at = "D" if i == j else "E"
                else:
                    if a[i] > dd:
                        a[j] = a[i]
                        j -= 1
                        at = "D" if i == j else "E"
                    else:
                        i += 1
                        at = "D" if i == j else "F"
            a[i] = dd
            if i - e < h - i:
                table.append((i + 1, h))
                h = i - 1
            else:
                table.append((e, i - 1))
                e = i + 1
            deepest = max(deepest, len(table))
        elif table:
            e, h = table.pop()
        else:
            return a[1:], comps, deepest


def main(top):
    H = lambda n: sum((F(1, k) for k in range(1, n + 1)), F(0))
    lbar = lambda n: 2 * (H(n + 1) - 1)
    lint = lambda n: F(n + 1, n) * lbar(n) - 1
    for n in range(1, top + 1):
        perms = list(permutations(range(1, n + 1)))
        trees = [tree(p) for p in perms]
        V, V1 = sum(map(open_sum, trees)), sum(map(internal_sum, trees))
        assert F(V, fact(n + 1)) == lbar(n)                                   # (1)
        assert F(V1, n * fact(n)) == lint(n)                                  # (2)
        assert 2 * math.log(n / 2 + 1) < lbar(n) < 2 * math.log(n + 1)        # (3)
        path = sum(deletion_path(t, y) for t in trees for y in range(1, n + 1))
        assert F(path, n * fact(n)) == lbar(n) + F(1, n) * (H(n) - 2 + F(2, n + 1))  # (4)
        count, shapes, so, si = Counter(), Counter(), 0, 0
        for p, t in zip(perms, trees):
            for y in p:
                D = delete(t, y)
                assert D == tree(d(p, y))
                count[ranks(d(p, y))] += 1
                shapes[shape(D)] += 1
                so, si = so + open_sum(D), si + internal_sum(D)
        assert len(count) == fact(n - 1) and set(count.values()) == {n * n}
        fresh = Counter(shape(tree(p)) for p in permutations(range(n - 1)))
        assert shapes == Counter({s: n * n * c for s, c in fresh.items()})
        assert F(so, n * n * fact(n)) == lbar(n - 1)                          # (5)
        if n > 1:
            assert F(si, (n - 1) * n * fact(n)) == lint(n - 1)                # (6)
        runs = [algol_sort(p) for p in perms]
        assert all(r[0] == list(range(1, n + 1)) for r in runs)
        assert F(sum(r[1] for r in runs), fact(n)) == n * lint(n) - n         # (7)
        assert max(r[1] for r in runs) == n * (n - 1) // 2
        assert all(2 ** r[2] <= n for r in runs)
        print(f"n = {n}: all formulas hold")
    # Section 2.1.3 asserts more: that the formulas persist under insertions and
    # deletions in any order. Three insertions, a deletion and an insertion of
    # keys in random relative order already give a different tree.
    c = Counter()
    for p in permutations(range(4)):
        for y in p[:3]:
            c[shape(insert(delete(tree(p[:3]), y), p[3]))] += 1
    leaf = (None, None)
    print("balanced 3-node tree after insert x3, delete, insert:",
          F(c[(leaf, leaf)], 72), "(fresh random tree: 1/3)")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 7)
