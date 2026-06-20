/- #eval validation of the Connes–Kreimer antipode on small forests.
   Pure core Lean (no Mathlib). The antipode S is EXTRACTED from three formulas —
   coproduct (coprodForest), product (forest concatenation = ++), and the counit
   structure (the unit term is the unique empty-right cut) — via the recursion
   S⋆id = η∘ε. Then validated INDEPENDENTLY by the other-side convolution id⋆S = η∘ε. -/

namespace CKEval

inductive RTree where
  | node : List RTree → RTree
deriving Repr, Inhabited

abbrev Forest := List RTree
abbrev Tens := List (Forest × Forest)

def tmul (x y : Tens) : Tens :=
  x.flatMap (fun (p, r) => y.map (fun (p', r') => (p ++ p', r ++ r')))

mutual
  def coprodTree : RTree → Tens
    | .node F => ([RTree.node F], []) :: (coprodForest F).map (fun (p, r) => (p, [RTree.node r]))
  def coprodForest : Forest → Tens
    | []      => [([], [])]
    | t :: ts => tmul (coprodTree t) (coprodForest ts)
end

/-- A k-combination of forests, coefficients in ℤ. -/
abbrev Combo := List (Forest × Int)

def fkey (f : Forest) : String := toString (repr f)

def addTerm (acc : Combo) (t : Forest × Int) : Combo :=
  if acc.any (fun u => fkey u.1 == fkey t.1)
  then acc.map (fun v => if fkey v.1 == fkey t.1 then (v.1, v.2 + t.2) else v)
  else t :: acc

/-- Combine like forests, drop zero coefficients. -/
def normalize (c : Combo) : Combo := (c.foldl addTerm []).filter (fun u => u.2 ≠ 0)

/-- Antipode by the connected-graded recursion `S(x) = -Σ_{(p,r), r≠∅} S(p)·r`.
    The unique empty-right cut `(x,∅)` is the isolated `S(x)·1` term, dropped by the filter. -/
partial def antipode : Forest → Combo
  | []           => [([], 1)]
  | f@(_ :: _)   =>
    let terms := (coprodForest f).filter (fun pr => !pr.2.isEmpty)
    normalize ((terms.flatMap
      (fun pr => (antipode pr.1).map (fun sc => (sc.1 ++ pr.2, sc.2)))).map (fun sc => (sc.1, -sc.2)))

/-- `(id ⋆ S)(x) = Σ_{(p,r)} p · S(r)`. Should equal `η(ε(x))`: `1` if `x=∅`, else `0`. -/
def idStarS (x : Forest) : Combo :=
  normalize ((coprodForest x).flatMap (fun pr => (antipode pr.2).map (fun sc => (pr.1 ++ sc.1, sc.2))))

-- sample forests
def dot : Forest := [RTree.node []]                                   -- •
def l2 : Forest := [RTree.node [RTree.node []]]                       -- ladder •–•
def cherry : Forest := [RTree.node [RTree.node [], RTree.node []]]    -- root, two leaves
def twoDots : Forest := [RTree.node [], RTree.node []]                -- • •  (a 2-forest)
def l3 : Forest := [RTree.node [RTree.node [RTree.node []]]]          -- ladder of 3

-- antipode values
#eval normalize (antipode dot)      -- expect -•
#eval normalize (antipode l2)
#eval normalize (antipode cherry)
#eval normalize (antipode twoDots)
#eval normalize (antipode l3)

-- INDEPENDENT validation: id⋆S = η∘ε  (1 on ∅, 0 on every nonempty forest)
#eval idStarS dot        -- expect []  (= 0)
#eval idStarS l2         -- expect []
#eval idStarS cherry     -- expect []
#eval idStarS twoDots    -- expect []
#eval idStarS l3         -- expect []
#eval idStarS ([] : Forest)   -- expect [([], 1)]  (= 1)

/-! ### Part 2 validation — local nilpotency of `J = id − u∘ε` and the Eulerian idempotent.
    Independent computational corroboration (a different code path from the Lean proof
    `CK.Jc_pow_ofConv_sf_eq_zero`): the convolution power `J^{⋆k}` is computed directly by its
    cut-recursion and checked to vanish exactly when `k` exceeds the node count. -/

mutual
  def szT : RTree → Nat | .node F => 1 + szF F
  def szF : Forest → Nat | [] => 0 | t :: ts => szT t + szF ts
end

/-- `J^{⋆k}` on a basis forest, by the cut-recursion of the convolution engine:
    `J^{⋆0} = u∘ε` (1 on `∅`, else 0); `J^{⋆(k+1)}(f) = Σ_{(p,r) cut, p ≠ ∅} p · J^{⋆k}(r)`.
    (`J` keeps nonempty left legs and kills empty ones — exactly `J(p) = p` for `p ≠ ∅`.) -/
def Jpow : Nat → Forest → Combo
  | 0,     f => if f.isEmpty then [([], 1)] else []
  | k + 1, f =>
      normalize (((coprodForest f).filter (fun pr => !pr.1.isEmpty)).flatMap
        (fun pr => (Jpow k pr.2).map (fun sc => (pr.1 ++ sc.1, sc.2))))

def fact : Nat → Nat | 0 => 1 | n + 1 => (n + 1) * fact n

/-- `n! · e⁽¹⁾(f)`, the first Eulerian idempotent cleared of denominators (so the data stay
    integer): `e⁽¹⁾ = Σ_{k≥1} ((-1)^{k+1}/k)·J^{⋆k}`, finite since `J^{⋆k}(f)=0` for `k > |f|`.
    The displayed combination divided by `fact (szF f)` is `e⁽¹⁾(f)`. -/
def scaledE1 (f : Forest) : Combo :=
  let n := szF f
  let N := fact n
  normalize ((List.range (n + 1)).flatMap (fun k =>
    if k == 0 then [] else
      (Jpow k f).map (fun sc => (sc.1, (if k % 2 == 0 then -1 else 1) * (N / k) * sc.2))))

-- THRESHOLD DATA: J^{⋆k}(f) length per k. Vanishes (length 0) exactly for k = 0 and k > |f|;
-- nonzero for 1 ≤ k ≤ |f|. This both confirms the theorem (k > |f| ⟹ 0) and shows it is sharp.
#eval szF dot     -- 1
#eval (List.range 4).map (fun k => (k, (Jpow k dot).length))      -- [(0,0),(1,1),(2,0),(3,0)]
#eval szF l2      -- 2
#eval (List.range 5).map (fun k => (k, (Jpow k l2).length))       -- nonzero only k=1,2
#eval szF cherry  -- 3
#eval (List.range 6).map (fun k => (k, (Jpow k cherry).length))   -- nonzero only k=1,2,3
#eval szF l3      -- 3
#eval (List.range 6).map (fun k => (k, (Jpow k l3).length))       -- nonzero only k=1,2,3

-- EULERIAN IDEMPOTENT DATA (n!·e⁽¹⁾): a primitive (•) is fixed; ladders project to their
-- primitive part. Divide each printout by fact(szF f) to read e⁽¹⁾.
#eval scaledE1 dot      -- fact 1 = 1; expect [(•,1)]  (• is primitive ⟹ e⁽¹⁾(•)=•)
#eval scaledE1 l2       -- fact 2 = 2; 2·e⁽¹⁾(l2)
#eval scaledE1 cherry   -- fact 3 = 6; 6·e⁽¹⁾(cherry)
#eval scaledE1 l3       -- fact 3 = 6; 6·e⁽¹⁾(l3)

/-! ### Rational `e⁽¹⁾` and a numerical IDEMPOTENCY test `e⁽¹⁾∘e⁽¹⁾ = e⁽¹⁾`.
    FINDING: idempotency HOLDS on `•`, `ℓ₂`, `••` (things `e⁽¹⁾` fixes or kills) but FAILS on the
    cherry — because this planar Hopf algebra is neither commutative nor cocommutative, and the
    Eulerian idempotents are orthogonal idempotents only in the (co)commutative case (Patras, Loday).
    The cherry failure is exactly the `•·ℓ₂` vs `ℓ₂·•` asymmetry. So genuine idempotency / the
    Hodge–Eulerian decomposition is a property of the COMMUTATIVE quotient, not the planar algebra. -/

abbrev ComboQ := List (Forest × Rat)

def addTermQ (acc : ComboQ) (t : Forest × Rat) : ComboQ :=
  if acc.any (fun u => fkey u.1 == fkey t.1)
  then acc.map (fun v => if fkey v.1 == fkey t.1 then (v.1, v.2 + t.2) else v)
  else t :: acc

def normalizeQ (c : ComboQ) : ComboQ := (c.foldl addTermQ []).filter (fun u => u.2 ≠ 0)

def qScale (s : Rat) (c : Combo) : ComboQ := c.map (fun (f, n) => (f, s * (n : Rat)))

/-- The actual first Eulerian idempotent over ℚ: `e⁽¹⁾(f) = Σ_{k=1}^{|f|} ((-1)^{k+1}/k)·J^{⋆k}(f)`. -/
def e1Q (f : Forest) : ComboQ :=
  normalizeQ ((List.range (szF f + 1)).flatMap (fun (k : Nat) =>
    if k == 0 then [] else qScale (((-1 : Rat)) ^ (k + 1) / (k : Rat)) (Jpow k f)))

/-- Linear extension of `e⁽¹⁾` applied to a ℚ-combination. -/
def applyE1Q (c : ComboQ) : ComboQ :=
  normalizeQ (c.flatMap (fun (f, a) => (e1Q f).map (fun (g, b) => (g, a * b))))

def cqGet (c : ComboQ) (f : Forest) : Rat :=
  (c.filter (fun u => fkey u.1 == fkey f)).foldl (fun acc u => acc + u.2) 0

/-- Coefficient-wise equality of two ℚ-combinations. -/
def cqEq (a b : ComboQ) : Bool := (a ++ b).all (fun u => cqGet a u.1 == cqGet b u.1)

-- e⁽¹⁾ over ℚ (the genuine idempotent, not scaled)
#eval e1Q dot      -- [(•,1)]
#eval e1Q l2       -- l2 − (1/2)••
#eval e1Q cherry
#eval e1Q l3

/-! ### Adams operators `Ψₙ = id^{⋆n}` and the eigenvalue on primitives `Ψₙ(•) = n·•`.
    `Ψ₀ = u∘ε`; `Ψ_{k+1}(f) = Σ_{(p,r) cut of f} p · Ψ_k(r)` (id keeps every left leg). -/
def Psi : Nat → Forest → Combo
  | 0,     f => if f.isEmpty then [([], 1)] else []
  | k + 1, f =>
      normalize ((coprodForest f).flatMap
        (fun pr => (Psi k pr.2).map (fun sc => (pr.1 ++ sc.1, sc.2))))

-- Ψₙ(•) = n·•  (• is primitive ⟹ eigenvalue n). Expect coefficient = n.
#eval (List.range 5).map (fun n => (n, Psi n dot))   -- [(0,0),(1,1·•),(2,2·•),(3,3·•),(4,4·•)]
-- Ψₙ on a NON-primitive (ℓ₂) is NOT n·ℓ₂ — the eigenvalue law is special to primitives.
#eval Psi 2 l2          -- ≠ 2·ℓ₂ (extra •• term)
-- S = Ψ₋₁ acts as −1 on the primitive: antipode(•) = −•  (cf. Psi-eigenvalue at n = −1)
#eval antipode dot      -- [(•,-1)]

-- NUMERICAL IDEMPOTENCY TEST: e⁽¹⁾(e⁽¹⁾ f) = e⁽¹⁾ f ?
#eval cqEq (applyE1Q (e1Q dot)) (e1Q dot)         -- true  (• is fixed)
#eval cqEq (applyE1Q (e1Q l2)) (e1Q l2)           -- true  (ℓ₂ → primitive part, •• killed)
#eval cqEq (applyE1Q (e1Q twoDots)) (e1Q twoDots) -- true  (•• killed)
#eval cqEq (applyE1Q (e1Q cherry)) (e1Q cherry)   -- FALSE — planar non-commutativity (•·ℓ₂ ≠ ℓ₂·•)
#eval cqEq (applyE1Q (e1Q l3)) (e1Q l3)           -- true

end CKEval
