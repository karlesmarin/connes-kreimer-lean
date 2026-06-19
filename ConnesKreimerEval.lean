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

end CKEval
