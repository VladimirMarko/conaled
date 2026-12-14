import Reader

/-! Build ordinary kernel data from an independently loaded reference
and the installed project. Quotation and environment selection are host
operations. Downstream proofs check the data they receive. -/

open Lean

deriving instance ToExpr for LevelMVarId
deriving instance ToExpr for Level
deriving instance ToExpr for MVarId
deriving instance ToExpr for FVarId
deriving instance ToExpr for Literal
deriving instance ToExpr for BinderInfo
deriving instance ToExpr for String.Pos.Raw
deriving instance ToExpr for Substring.Raw
deriving instance ToExpr for SourceInfo
deriving instance ToExpr for Syntax.Preresolved
deriving instance ToExpr for Syntax
deriving instance ToExpr for DataValue
deriving instance ToExpr for KVMap
deriving instance ToExpr for Expr
deriving instance ToExpr for ReducibilityHints
deriving instance ToExpr for DefinitionSafety
deriving instance ToExpr for ConstantVal
deriving instance ToExpr for DefinitionVal
deriving instance ToExpr for TheoremVal

open AuthorSource
deriving instance ToExpr for AuthorSource.Term
deriving instance ToExpr for Entry

def recordExpr : ConstantInfo → Except String Expr
  | .defnInfo d => pure (mkApp (mkConst ``ConstantInfo.defnInfo) (toExpr d))
  | .thmInfo t => pure (mkApp (mkConst ``ConstantInfo.thmInfo) (toExpr t))
  | _ => throw "wrong kind"

open Lean.Elab Command

/-- Install data for reduction only. Executable code is unnecessary. -/
def install (name : Name) (type value : Expr) : CommandElabM Unit := do
  liftCoreM <| addDecl <| .defnDecl
    { name, type, value, levelParams := [], hints := .abbrev, safety := .safe }

/-- Query both snapshots at every import, and only the live snapshot
at the authored names. Every lookup gets its own named record. -/
elab "#snap " ns:ident file:str : command => do
  let bytes ← IO.FS.readBinFile file.getString
  let some text := String.fromUTF8? bytes | throwError "expected UTF-8"
  unless text.toUTF8 == bytes do throwError "failed round trip"
  let some es := readFile bytes | throwError "input"
  let pre := ns.getId
  unless pre == `Base || pre == `Live do throwError "expected Base or Live"
  if pre == `Live then
    install `Live.text (mkConst ``String) (toExpr text)
    install `Live.letters (mkApp (mkConst ``List [.zero]) (mkConst ``Char)) (toExpr text.toList)
    install `Live.entries (mkApp (mkConst ``List [.zero]) (mkConst ``Entry)) (toExpr es)
  let record := mkConst ``ConstantInfo
  let pair := mkApp2 (mkConst ``Prod [.zero,.zero]) (mkConst ``Name) record
  let ls := mkApp (mkConst ``List [.zero]) pair
  let mut table := mkApp (mkConst ``List.nil [.zero]) pair
  for e in es.reverse do
    if pre == `Base && !(e matches .use _) then continue
    let n := e.key.2
    let row := pre ++ n
    let a ← getConstInfo n
    let val ← ofExcept (recordExpr a)
    install row record val
    let item := mkApp4 (mkConst ``Prod.mk [.zero,.zero]) (mkConst ``Name) record
      (toExpr n) (mkConst row)
    table := mkApp3 (mkConst ``List.cons [.zero]) pair item table
  install (pre ++ `items) ls table

elab "#example_pattern" : command => do
  let s := common ++ Variant.once.pattern
  let some es := readFile s.toUTF8 | throwError "bad pattern"
  install `keys (mkApp (mkConst ``List [.zero]) (mkConst ``Entry)) (toExpr es)
  install `chars (mkApp (mkConst ``List [.zero]) (mkConst ``Char)) (toExpr s.toList)
  install `leftChars (mkApp (mkConst ``List [.zero]) (mkConst ``Char)) (toExpr common.toList)
  install `rightChars (mkApp (mkConst ``List [.zero]) (mkConst ``Char)) (toExpr Variant.once.pattern.toList)
