import Hybrid
open Lean Elab Command AuthorSource Joint Frontier
run_cmd do
  let some es := readFile (← IO.FS.readBinFile "input.forms") | throwError "bad source"
  let mut proof := mkConst ``fits_nil
  let mut tail := toExpr ([] : List Entry)
  let ty := mkApp (mkConst ``Option [.zero]) (mkConst ``ConstantInfo)
  let refl := fun e => mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty e
  for e in es.reverse do
    let n := toExpr e.key.2
    let b := refl (mkApp (mkConst ``live) n)
    match e with
    | .use x =>
      let a := refl (mkApp (mkConst ``base) n)
      proof := mkApp5 (mkConst ``fits_use) (toExpr x) tail a b proof
    | .declare x p kind value =>
      proof := mkApp7 (mkConst ``fits_declare) (toExpr x) (toExpr p) (toExpr kind) (toExpr value) tail b proof
    tail := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Entry) (toExpr e) tail
  let type := mkApp (mkConst ``Fits) (mkConst ``Live.entries)
  liftCoreM <| addDecl <| .thmDecl {name := `source_fit, type, value := proof, levelParams := []}

theorem jointly :
    check refTable newTable current.toUTF8 = .ok ⟨.once, 53⟩ ∧
    ∀ n, Reach refTable roots Slice.ends n → Same refTable newTable n :=
  ⟨transported source_fit, agree aligned base live⟩
#print axioms jointly
