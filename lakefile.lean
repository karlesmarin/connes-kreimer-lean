import Lake
open Lake DSL

package «connes_kreimer_lean» where
  -- mathlib-style settings
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

-- Pinned to the exact Mathlib revision the development was built against
-- (Lean toolchain: see `lean-toolchain`). Run `lake exe cache get` before `lake build`.
require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "701fb6e9c3b9285968b375d19886bfc5ca134840"

@[default_target]
lean_lib «ConnesKreimer» where
  -- The Connes–Kreimer / Foissy Hopf algebra of (planar) rooted trees: the cut coproduct,
  -- its coassociativity, the bialgebra compatibility, and a connected-graded antipode,
  -- assembled into a genuine Mathlib `HopfAlgebra` instance. First combinatorial
  -- renormalization Hopf algebra in any proof assistant (catalog-checked 2026-06).

lean_lib «ConnesKreimerEval» where
  -- `#eval` validation of the coproduct and antipode against hand-computed admissible cuts
  -- (core Lean, no Mathlib), and the independent `id ⋆ S = η∘ε` two-sided check.
