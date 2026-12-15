import Tree
import Generate

open Lean Elab Command

namespace Joint

/-- Decode only proposals. The row proofs check every edge against the quotation. -/
def names (key : Name) : CommandElabM (Array Name) := do
  let some body := (← getConstInfo key).value? | throwError "missing list {key}"
  let mut rest := body
  let mut out := #[]
  for _ in [:30000] do
    if rest.isAppOfArity ``List.nil 1 then return out
    let some (_,head,tail) := rest.app3? ``List.cons | throwError "invalid list {key}"
    let some n := head.name? | throwError "invalid name in {key}"
    out := out.push n
    rest := tail
  throwError "too many entries in {key}"

def indexExpr (pre : Name) (xs : Array Name) : Nat → Expr
  | 0 => mkConst ``Index.leaf
  | depth + 1 =>
    if xs.isEmpty then mkConst ``Index.leaf else
    let i := xs.size / 2
    let k := xs[i]!
    mkApp4 (mkConst ``Index.branch)
      (indexExpr pre (xs.extract 0 i) depth) (toExpr k)
      (mkConst (pre ++ k)) (indexExpr pre (xs.extract (i+1) xs.size) depth)

elab "#indexJoint " pre:ident label:ident : command => do
  let keys ← names (pre.getId ++ `keys)
  let depth := keys.size.log2 + 1
  install label.getId (mkConst ``Index) (indexExpr pre.getId (keys.qsort Name.lt) depth)

end Joint
