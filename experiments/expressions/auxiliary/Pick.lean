import Examples.CharacterSource
import ReadOne

namespace Auxiliary
open Lean AuthorSource SquareKit.Internal GraphArtifactEquality

/-- First different constant on corresponding application and lambda spines. -/
def mismatch : E → E → Option (Name × Name)
  | .const x _, .const y _ => if x = y then none else some (x,y)
  | .app f x, .app h y | .lam f x, .lam h y | .all f x, .all h y =>
    mismatch f h <|> mismatch x y
  | _, _ => none

def detail (env : Snapshot) (n : Name) (ps : List Permit) : Globals → List Entry → String
  | _, [] => "missing source declaration"
  | g, e :: es =>
    if e.key.2 ≠ n then detail env n ps (e.key :: g) es else Id.run do
      let (.declare _ false ty (some t), some (.defnInfo d)) := (e, env n)
        | return "expected a definition"
      unless supports false n (.defnInfo d) && matchesTerm g ty d.type do
        return "check declaration metadata or declared type"
      let some x := resolve g [] t | return "source resolution failed"
      let some y := CoreSyntax.Expr.ofLean d.value | return "unsupported installed expression"
      let some z := follow g env ps y | return "check path, helper eligibility and binder"
      if x = z then return "match"
      if let some (a,b) := mismatch x z then return s!"expected {a}, recovered {b}"
      return "ordered expression differs"

/- The path proposes a helper. Run checks the separate explicit site on the
quoted data. The printed quotations are only for the history comparison. -/
open Lean.Elab Command in
elab "#pick " ident:ident path:str file:str : command => do
  let bytes ← IO.FS.readBinFile file.getString
  let some text := String.fromUTF8? bytes | throwError "invalid UTF-8"
  unless text.toUTF8 == bytes do throwError "failed round trip"
  let some es := readFile text.toUTF8 | throwError "input"
  let target := ident.getId
  let site ← path.getString.toList.mapM fun
    | 'b' => pure Side.body
    | 'f' => pure Side.fn
    | 'x' => pure Side.arg
    | _ => throwError "invalid step"
  let rootInfo ← getConstInfo target
  let some value := rootInfo.value? true | throwError "no value"
  let some e := CoreSyntax.Expr.ofLean value | throwError "unsupported root"
  let some helper := locate site e | throwError "no theorem at site"
  let a ← ofExcept (recordExpr rootInfo)
  let aux ← getConstInfo helper
  let b ← ofExcept (recordExpr aux)
  IO.FS.writeFile "records" s!"{repr a}\n{repr b}\n"
  install `auxName (mkConst ``Name) (toExpr helper)
  install `actual (mkConst ``ConstantInfo) a
  install `auxInfo (mkConst ``ConstantInfo) b
  let ls := mkApp (mkConst ``List [.zero]) (mkConst ``Entry)
  install `entries ls (toExpr es)
  let chars := mkApp (mkConst ``List [.zero]) (mkConst ``Char)
  let ss := text.toList
  for (tag, part) in [(`firstChars, ss.take 4600), (`nextChars, (ss.drop 4600).take 4600),
      (`lastChars, ss.drop 9200)] do
    install tag chars (toExpr part)
  let env : Snapshot := fun n =>
    if n = target then some rootInfo else if n = helper then some aux else none
  logInfo m!"{target} at {path.getString} uses {helper}"
  for ps in [[], [⟨site,helper⟩]] do
    let ok := atSite env target ps [] es
    let why := detail env target ps [] es
    unless ok == (why == "match") do throwError "inconsistent diagnostic"
    logInfo m!"{ps.length} expansion(s) accepted={ok}, {why}"

end Auxiliary
