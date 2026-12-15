import Links
import Balanced
open Lean Elab Command Joint
namespace Produce

theorem at_exit (tree : Joint.Index) (ex : List Name) (k : Name)
    (h : ex.contains k = true) : Known tree ex k :=
  .inr (List.contains_iff_mem.mp h)
def t := mkConst ``tested
def exits := mkConst ``Slice.ends
def prove (type value : Expr) (key : Name) : CommandElabM Unit := do
  let name := key
  liftCoreM <| addDecl <| .thmDecl {name, type, value, levelParams := []}

def someRow (a : Expr) := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``ConstantInfo) a
def ci (k : Name) := mkConst (`Slice ++ k)
def known (k : Name) := mkApp3 (mkConst ``Joint.Known) t exits (toExpr k)
def refl (type val : Expr) := mkApp2 (mkConst ``Eq.refl [.succ .zero]) type val
def opt (ty : Expr) := mkApp (mkConst ``Option [.zero]) ty
def ns := mkApp (mkConst ``List [.zero]) (mkConst ``Name)

def cert (xs : Array Name) : Nat → Expr
  | 0 => mkConst ``True.intro
  | d+1 =>
    if xs.isEmpty then mkConst ``True.intro else
      let i := xs.size/2
      let l := xs.extract 0 i
      let r := xs.extract (i+1) xs.size
      let k := xs[i]!
      mkAppN (mkConst ``Joint.finish) #[t,exits,indexExpr `Slice l d,toExpr k,ci k,indexExpr `Slice r d,
        mkConst (`RowProof ++ k),cert l d,cert r d]

run_cmd do
  let ks := (← Joint.names `Slice.keys).qsort Name.lt
  let membership := ks.foldl (fun (s : NameSet) k => s.insert k) {}
  let mut done : NameSet := {}
  for k in ks do
    let a := ci k
    let rhs := someRow a
    let lhs := mkApp2 (mkConst ``Joint.get) t (toExpr k)
    let ty := opt (mkConst ``ConstantInfo)
    let eq := mkApp3 (mkConst ``Eq [.succ .zero]) ty lhs rhs
    prove eq (refl ty rhs) (`LookupProof ++ k)
    let pr := mkApp5 (mkConst ``Joint.hit) t exits (toExpr k) a (mkConst (`LookupProof ++ k))
    prove (known k) pr (`HitProof ++ k)
  for k in ks do
    let children ← Joint.names (`Slice.children ++ k)
    let mut es := toExpr ([] : List Name)
    let mut p := mkApp2 (mkConst ``Joint.nil) t exits
    for m in children.reverse do
      unless membership.contains m || done.contains m do
        let eq := refl (mkConst ``Bool) (mkConst ``Bool.true)
        let endProof := mkApp4 (mkConst ``at_exit) t exits (toExpr m) eq
        prove (known m) endProof (`HitProof ++ m)
        done := done.insert m
      p := mkApp6 (mkConst ``Joint.cons) t exits (toExpr m) es (mkConst (`HitProof ++ m)) p
      es := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Name) (toExpr m) es
    let arg := es
    let rhs := mkApp2 (mkConst ``Option.some [.zero]) ns arg
    let g := refl (opt ns) rhs
    let pr := mkApp8 (mkConst ``Joint.link) t exits (toExpr k) (ci k) arg (mkConst (`LookupProof ++ k)) g p
    prove (mkApp3 (mkConst ``Joint.Row) t exits (toExpr k)) pr (`RowProof ++ k)
  let ty := mkApp2 (mkConst ``Joint.All) (mkApp2 (mkConst ``Joint.Row) t exits) t
  prove ty (cert ks (ks.size.log2 + 1)) `accepted_table
end Produce
