#!/usr/bin/env python3
"""
butcher_order.py — Runge-Kutta order conditions from rooted trees, in exact arithmetic.

The theory, in practice
-----------------------
The companion papers formalize, in Lean 4, the Connes-Kreimer / Butcher Hopf algebra of rooted trees
(and its commutative quotient, where the Eulerian idempotent e^(1)=log_* is idempotent). The single
most concrete use of that algebra is numerical: **a Runge-Kutta method has order p iff a finite set of
equations, indexed by rooted trees of up to p nodes, all hold.** This script enumerates those trees and
checks the equations for a given Butcher tableau, in exact rational arithmetic.

For each rooted tree t:
  * order |t|      = number of nodes,
  * density gamma(t) (the "tree factorial"): gamma(•)=1, gamma([t1..tm]) = |t| * prod_k gamma(t_k),
  * elementary weight Phi(t) of the method (A, b): the tableau-dependent sum below.
The method has order >= p  <=>  Phi(t) = 1/gamma(t) for every tree with |t| <= p   (Butcher 1972).

The rooted trees enumerated here are exactly the basis of the Hopf algebra machine-checked in
  - "How a Tree Remembers Its Cuts"  (the planar Hopf algebra, Zenodo 10.5281/zenodo.20762280)
  - "How a Tree Forgets Its Order"   (the commutative quotient + e^(1)oe^(1)=e^(1), Zenodo 10.5281/zenodo.20774821)
Their count per order is OEIS A000081 (1, 1, 2, 4, 9, 20, 48, ...), asserted in --selftest.

This is the Python front-end of a "certified Runge-Kutta" tool: the combinatorics computed here are
exactly what the Lean development backs formally. The backward-error / modified-equation half (via
log_* = the Eulerian idempotent) is the documented next step — see README.
"""
from __future__ import annotations
from fractions import Fraction
from functools import lru_cache
from collections import Counter
import math
import argparse

# A rooted tree is a *canonical* tuple of child trees; the single node • is the empty tuple ().
Tree = tuple


@lru_cache(maxsize=None)
def order(t: Tree) -> int:
    """Number of nodes."""
    return 1 + sum(order(c) for c in t)


@lru_cache(maxsize=None)
def gamma(t: Tree) -> int:
    """Density (tree factorial): gamma(•)=1, gamma([t1..tm]) = |t| * prod gamma(t_k)."""
    g = order(t)
    for c in t:
        g *= gamma(c)
    return g


@lru_cache(maxsize=None)
def sigma(t: Tree) -> int:
    """Symmetry: sigma(•)=1, sigma([t_k^{m_k}]) = prod m_k! * sigma(t_k)^{m_k}."""
    s = 1
    for sub, m in Counter(t).items():
        s *= math.factorial(m) * sigma(sub) ** m
    return s


def render(t: Tree) -> str:
    """Bracket notation: • is a leaf; [..] is a root over its children."""
    if t == ():
        return "•"
    return "[" + "".join(render(c) for c in t) + "]"


def generate_trees(max_order: int) -> dict[int, list[Tree]]:
    """All rooted trees with up to `max_order` nodes, in canonical form (children sorted)."""
    trees: dict[int, list[Tree]] = {1: [()]}
    for n in range(2, max_order + 1):
        avail: list[Tree] = []
        for k in range(1, n):
            avail.extend(trees[k])
        avail.sort(key=lambda t: (order(t), t))
        seen: set[Tree] = set()
        res: list[Tree] = []
        for children in _child_multisets(avail, n - 1):
            t = tuple(sorted(children))  # canonical: children sorted
            if t not in seen:
                seen.add(t)
                res.append(t)
        trees[n] = sorted(res)
    return trees


def _child_multisets(avail: list[Tree], target: int):
    """Yield multisets (as tuples) of trees from `avail` whose orders sum to `target`,
    picked in non-decreasing index order so each multiset is generated once."""
    def rec(start: int, remaining: int):
        if remaining == 0:
            yield ()
            return
        for i in range(start, len(avail)):
            o = order(avail[i])
            if o > remaining:
                break  # avail sorted by order
            for rest in rec(i, remaining - o):
                yield (avail[i],) + rest
    yield from rec(0, target)


def phi_vec(t: Tree, A: list[list[Fraction]]) -> list[Fraction]:
    """Per-stage elementary weights Phi_i(t):
       Phi_i(•) = 1;  Phi_i([t1..tm]) = prod_k ( sum_j A[i][j] Phi_j(t_k) )."""
    s = len(A)
    if t == ():
        return [Fraction(1)] * s
    child_vecs = [phi_vec(c, A) for c in t]
    out: list[Fraction] = []
    for i in range(s):
        p = Fraction(1)
        for cv in child_vecs:
            p *= sum(A[i][j] * cv[j] for j in range(s))
        out.append(p)
    return out


def phi(t: Tree, A: list[list[Fraction]], b: list[Fraction]) -> Fraction:
    """Elementary weight Phi(t) = sum_i b_i Phi_i(t)."""
    pv = phi_vec(t, A)
    return sum(b[i] * pv[i] for i in range(len(b)))


def check_order(A, b, max_order=6):
    """Return (attained_order, rows) where rows = [(tree, |t|, Phi, 1/gamma, ok), ...]."""
    trees = generate_trees(max_order)
    rows = []
    order_ok = {}
    for n in range(1, max_order + 1):
        ok_n = True
        for t in trees[n]:
            val = phi(t, A, b)
            tgt = Fraction(1, gamma(t))
            ok = val == tgt
            rows.append((t, n, val, tgt, ok))
            ok_n = ok_n and ok
        order_ok[n] = ok_n
    p = 0
    for n in range(1, max_order + 1):
        if order_ok[n]:
            p = n
        else:
            break
    return p, rows


# --- a small library of classic explicit methods: (name, A, b, c, expected_order) ---
def _frac_tableau(A, b):
    A = [[Fraction(x) for x in row] for row in A]
    b = [Fraction(x) for x in b]
    return A, b


def methods():
    F = Fraction
    out = {}
    out["euler"] = (*_frac_tableau([[0]], [1]), 1)
    out["midpoint"] = (*_frac_tableau([[0, 0], [F(1, 2), 0]], [0, 1]), 2)
    out["heun"] = (*_frac_tableau([[0, 0], [1, 0]], [F(1, 2), F(1, 2)]), 2)
    out["rk4"] = (*_frac_tableau(
        [[0, 0, 0, 0], [F(1, 2), 0, 0, 0], [0, F(1, 2), 0, 0], [0, 0, 1, 0]],
        [F(1, 6), F(1, 3), F(1, 3), F(1, 6)]), 4)
    out["ralston2"] = (*_frac_tableau([[0, 0], [F(2, 3), 0]], [F(1, 4), F(3, 4)]), 2)
    # a deliberately broken RK4 (last weight wrong) — should collapse to order 1
    out["rk4_broken"] = (*_frac_tableau(
        [[0, 0, 0, 0], [F(1, 2), 0, 0, 0], [0, F(1, 2), 0, 0], [0, 0, 1, 0]],
        [F(1, 6), F(1, 3), F(1, 3), F(1, 7)]), 0)
    return out


def report(name, A, b, max_order=6):
    p, rows = check_order(A, b, max_order)
    print(f"\n=== {name}: attained order = {p} ===")
    print(f"{'tree':<10}{'|t|':>4}{'Phi':>12}{'1/gamma':>12}   ok")
    for t, n, val, tgt, ok in rows:
        print(f"{render(t):<10}{n:>4}{str(val):>12}{str(tgt):>12}   {'.' if ok else 'X'}")
    return p


def selftest():
    # rooted-tree counts must be OEIS A000081
    trees = generate_trees(8)
    counts = [len(trees[n]) for n in range(1, 9)]
    assert counts == [1, 1, 2, 4, 9, 20, 48, 115], counts
    # density / order spot checks
    leaf = ()
    t2 = ((),)            # [•]
    t3a = ((), ())        # [••]
    t3b = (((),),)        # [[•]]
    assert (gamma(leaf), gamma(t2), gamma(t3a), gamma(t3b)) == (1, 2, 3, 6)
    assert (order(t3b), render(t3b)) == (3, "[[•]]")
    # every classic method attains exactly its known order
    for name, (A, b, exp) in methods().items():
        p, _ = check_order(A, b, max_order=6)
        assert p == exp, f"{name}: got {p}, expected {exp}"
    print("selftest OK — tree counts A000081, classic methods at expected order:",
          {n: counts[n - 1] for n in range(1, 9)})


def main():
    ap = argparse.ArgumentParser(description="Runge-Kutta order conditions from rooted trees.")
    ap.add_argument("method", nargs="?", default="all",
                    help="euler|midpoint|heun|ralston2|rk4|rk4_broken|all")
    ap.add_argument("--order", type=int, default=6, help="max tree order to check")
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args()
    if args.selftest:
        selftest()
        return
    M = methods()
    names = list(M) if args.method == "all" else [args.method]
    for nm in names:
        A, b, _ = M[nm]
        report(nm, A, b, args.order)


if __name__ == "__main__":
    main()
