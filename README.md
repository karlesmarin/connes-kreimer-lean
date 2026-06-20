# The Connes–Kreimer / Butcher Hopf Algebra of Rooted Trees — and its commutative quotient — in Lean 4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.20762280.svg)](https://doi.org/10.5281/zenodo.20762280)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.20774821.svg)](https://doi.org/10.5281/zenodo.20774821)

A machine-checked formalization in **Lean 4 / Mathlib** of the **Connes–Kreimer / Butcher / Foissy
Hopf algebra of rooted trees** — the combinatorial Hopf algebra behind perturbative renormalization
and the order theory of Runge–Kutta methods. Every headline result is **`sorry`-free**: `#print axioms`
reports only `propext`, `Classical.choice`, `Quot.sound`.

To the best of our knowledge (a focused search of the Lean/Mathlib, Isabelle/HOL **Archive of Formal
Proofs**, and Coq/Rocq ecosystems, June 2026) this is the **first combinatorial renormalization Hopf
algebra registered in any proof assistant**. Mathlib has the *target* — a `HopfAlgebra` typeclass,
`MonoidAlgebra`, `TensorProduct`, an abstract `PreLie` class citing Chapoton–Livernet — but builds no
rooted tree, no cut coproduct, and no combinatorial Hopf algebra of trees. This repository supplies it,
in the **planar (Foissy, noncommutative)** version, which is free of the quotient the commutative
version needs and so can be built first.

## The headline

> **Take a rooted tree and cut it.** Each admissible cut splits it into a pruned forest and a trunk,
> and the sum over all cuts is a coproduct `Δ`. The cuts are *coherent* — cutting twice in either
> order agrees, `(Δ⊗id)Δ = (id⊗Δ)Δ` — so the trees, their disjoint-union product, this coproduct, a
> counit, and an antipode assemble into a **Hopf algebra**. This is the algebra of renormalization
> (Connes–Kreimer) and, read another way, of Runge–Kutta order conditions (Butcher).

| Lean name | Statement | § of the paper |
|---|---|---|
| `CK.coprodForest` | the cut coproduct via the `B₊` (Grossman–Larson) cocycle | Coproduct |
| `CK.coprodForest_append` | `Δ` is multiplicative (combinatorial) | Coassociativity |
| `CK.coprod_coassoc` | the cuts cohere up to `List.Perm` (axioms: `propext`, `Quot.sound`) | Coassociativity |
| `CK.coassoc_map` | `(Δ⊗id)Δ = (id⊗Δ)Δ` as linear maps | Coassociativity |
| `CK.instCKCoalg` | `Coalgebra k (H k)` | Coassociativity |
| `CK.Δ_mul`, `CK.Δ_one` | `Δ(ab)=Δa·Δb`, `Δ(1)=1⊗1` | Bialgebra |
| `CK.instCKBialg` | `Bialgebra k (H k)` | Bialgebra |
| `CK.antipodeF` | connected-graded antipode recursion (`S(f)=−Σ_{r≠∅} S(p)·r`) | Antipode |
| `CK.leftAntipode_eq` | `μ(S⊗id)Δ = ηε` (left axiom, near-definitional) | Antipode |
| `CK.rightAntipode'_eq` | `μ(id⊗S')Δ = ηε` (mirror antipode `S'`) | Antipode |
| `CK.antipode_eq_antipode'` | `S = S'` via Mathlib's `WithConv` convolution monoid | Antipode |
| `CK.instCKHopf` | **`HopfAlgebra k (H k)`** | Antipode |

The carrier is `H k := MonoidAlgebra k (FreeMonoid RTree)` — the free module on planar forests with the
concatenation product. The grafting operator `B₊` is the `node` constructor. A hand-checkable example:
`Δ(•) = •⊗1 + 1⊗•`, `Δ(ℓ₂) = ℓ₂⊗1 + 1⊗ℓ₂ + •⊗•`, and `S(•) = −•`, `S(ℓ₂) = •• − ℓ₂`.

## Part II — the commutative quotient and the Eulerian idempotent

The companion paper **How a Tree Forgets Its Order** closes Part I's deferred agenda: it builds the
**commutative** (Butcher / Connes–Kreimer) algebra `H_ab = H/(ab−ba)` as a Mathlib `HopfAlgebra`
(`CK.instHabHopf`, the abelianization via Mathlib's `RingQuot`), and proves the first **Eulerian
idempotent** is idempotent on it — `e⁽¹⁾ ∘ e⁽¹⁾ = e⁽¹⁾` (`CK.eulerian1_idem_ab`) — the property that
**fails** on the planar algebra (the cherry counterexample, also formalized). Commutativity is the
operative hypothesis.

| Lean name | Statement |
|---|---|
| `CK.instHabHopf` | `H_ab` is a Mathlib `HopfAlgebra` (abelianization via `RingQuot`) |
| `PowerSeries.logOf_mul`, `logOf_pow` | `log(fg)=log f+log g`, `log(fⁿ)=n·log f`, by antiderivative uniqueness (**currently absent from Mathlib**) |
| `CK.adamsAb_mul`, `CK.adamsAb_comp` | Adams operators are algebra morphisms on `H_ab`; `Ψᵖ∘Ψq = Ψ^{pq}` |
| `CK.adamsAb_comp_JcAb_pow`, `CK.star_identity` | the eigen-transport `J_ab ↦ Yᵖ−1`, evaluated at the per-degree-nilpotent `J_ab` |
| `CK.adamsAb_eigen` | `Ψⁱ ∘ e⁽¹⁾ = i·e⁽¹⁾` (Adams eigen-relation) |
| `CK.alternating_choose_weighted`, `CK.brickC` | `Σᵢ(−1)^{j−i}C(j,i)·i = δ_{j,1}` (finite-difference collapse) |
| **`CK.eulerian1_idem_ab`** | **`e⁽¹⁾ ∘ e⁽¹⁾ = e⁽¹⁾` on `H_ab`** |

The keystone `PowerSeries.logOf_mul` / `logOf_pow` is independent of trees — a candidate for upstream
inclusion in Mathlib — and is also tracked standalone in [`PowerSeriesLogMul.lean`](PowerSeriesLogMul.lean).

## The papers

**I. How a Tree Remembers Its Cuts** — the planar Hopf algebra — English
([`rooted-trees-hopf-lean.pdf`](rooted-trees-hopf-lean.pdf)) and Spanish
([`rooted-trees-hopf-lean-es.pdf`](rooted-trees-hopf-lean-es.pdf)). DOI `10.5281/zenodo.20762280`.

**II. How a Tree Forgets Its Order** — the commutative quotient and the Eulerian idempotent — English
([`eulerian-idempotent-lean.pdf`](eulerian-idempotent-lean.pdf)) and Spanish
([`eulerian-idempotent-lean-es.pdf`](eulerian-idempotent-lean-es.pdf)). DOI `10.5281/zenodo.20774821`.

## Applications — run the theory

**▶ Live playground (no install, runs in your browser): https://karlesmarin.github.io/connes-kreimer-lean/**
— explore the coproduct and antipode, check Runge–Kutta order conditions, compute the modified equation,
and re-verify the formalized theorems, all in your browser (Pyodide, 0 telemetry). Source in
[`docs/`](docs/).

[`applications/bseries/`](applications/bseries/) is a dependency-free Python toolkit (exact
arithmetic) that turns the formalized algebra into something you can run: the admissible-cut coproduct
`Δ(t)` and the antipode `S(t)`, Runge–Kutta **order conditions** and leading error coefficients, and
the **modified equation** (backward-error analysis) via `log_⋆` — the Eulerian idempotent of Part II.
Its `--selftest` re-verifies the formalized theorems numerically (the antipode axiom
`m(S⊗id)Δ=ηε` for all trees up to order 6; `log_⋆(Euler) = f − (h/2)f'f + …`). See the
[applications README](applications/bseries/README.md).

## What this is, and what it is not

The mathematics is **classical throughout** — Connes–Kreimer (1998), Butcher, Foissy, Grossman–Larson,
Manchon. The contribution is the **formalization**. Specifically:

- Part I is the **planar (Foissy, noncommutative)** algebra, on ordered children (`List`). Its
  abelianization — the classical **commutative** Connes–Kreimer / Butcher algebra — is built in
  **Part II** (`CK.instHabHopf`, via `RingQuot`); the hard proof (coassociativity) is done once on the
  quotient-free type and transported, not re-run.
- It formalizes the **algebraic Hopf structure, not its uses**: no B-series order condition, no
  Birkhoff/BPHZ decomposition, no pre-Lie bracket is proved here. Those are the agenda below.
- "First in a proof assistant" is a **search result, not a theorem**; pointers to anything missed are
  welcome.

## Agenda (what this unlocks)

Roughly by effort: **B-series and the Butcher group**, hence **certified Runge–Kutta order
conditions** (an applied payoff — Mathlib has ODE existence but no order theory); the **free pre-Lie
algebra** and Grossman–Larson duality (a natural Mathlib-PR target plugging into the abstract
`PreLie`); and the jewel, the **Birkhoff decomposition** realizing BPHZ renormalization as a
factorization in the character group.

## Building

Requires [`elan`](https://github.com/leanprover/elan). The toolchain is pinned in `lean-toolchain`
(`leanprover/lean4:v4.30.0-rc2`); Mathlib is pinned in `lakefile.lean` (rev `701fb6e9c3`).

```bash
lake exe cache get      # prebuilt Mathlib oleans (recommended)
lake build ConnesKreimer
```

Verify the axiom footprint:

```lean
import ConnesKreimer
#print axioms CK.instCKHopf   -- propext, Classical.choice, Quot.sound
```

The single file `ConnesKreimer.lean` is self-contained (the combinatorial coassociativity core is
inlined). `ConnesKreimerEval.lean` is core-Lean `#eval` validation of the coproduct and antipode
against hand-computed cuts, plus the independent two-sided `id ⋆ S = η∘ε` check.

## Citing

```bibtex
@misc{Marin2026ConnesKreimerLean,
  author = {Mar\'in, Carles},
  title  = {How a Tree Remembers Its Cuts: the Connes--Kreimer--Foissy Hopf Algebra of Rooted Trees, Machine-Checked in Lean 4},
  year   = {2026},
  doi    = {10.5281/zenodo.20762280},
  note   = {Planar (Foissy) combinatorial renormalization Hopf algebra in Lean 4. \url{https://github.com/karlesmarin/connes-kreimer-lean}}
}

@misc{Marin2026EulerianIdempotentLean,
  author = {Mar\'in, Carles},
  title  = {How a Tree Forgets Its Order: the Eulerian Idempotent and the Adams Spectrum on the Commutative Connes--Kreimer--Butcher Hopf Algebra of Rooted Trees, Machine-Checked in Lean 4},
  year   = {2026},
  doi    = {10.5281/zenodo.20774821},
  note   = {Commutative quotient and the first Eulerian idempotency in Lean 4. \url{https://github.com/karlesmarin/connes-kreimer-lean}}
}
```

## Author and license

**Carles Marín** (independent researcher, `karlesmarin@gmail.com`). A large language model was used as a
coding assistant; every statement was independently verified by the Lean kernel, and all mathematics and
claims are the author's responsibility.

Licensed under the **Apache License 2.0** — see [`LICENSE`](LICENSE).
