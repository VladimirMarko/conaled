import Examples.SelectorSource

/-! Host check of the declaration stored by Lean, including proof argument syntax. -/
open Lean SquareKit.Author
namespace SelectionTrial

def parity (x : Point) : Nat := x.val % 2
def validBound (x : Number) := x < 4
def checkPoint (x : Number) (h : Valid x) : Point := ⟨x,h⟩
def project (x : Point) : Nat := Fin.val x

def compareDefs (actual expected : Name) : Elab.Command.CommandElabM Bool := do
  let .defnInfo a ← getConstInfo actual | return false
  let .defnInfo b ← getConstInfo expected | return false
  return a.levelParams == b.levelParams && a.type.equal b.type && a.value.equal b.value

abbrev plain := Nat
abbrev smallPoint := SquareKit.FiniteTheory.Value 3

open SquareKit.Internal

def agrees (e : Lean.Expr) (pattern : CoreSyntax.Expr) : Bool :=
  match CoreSyntax.Expr.ofLean e with
  | some decoded => decoded.toLean.equal pattern.toLean
  | none => false

def hex (s : String) : String :=
  let digit := fun i => "0123456789abcdef".toList[i]?.getD '?'
  s.toUTF8.data.foldl (fun out b =>
    (out.push (digit (b.toNat / 16))).push (digit (b.toNat % 16))) ""

def unproject (p : Lean.Expr) : Nat → Lean.Expr → Option Lean.Expr
  | n + 1, .lam x t body info => return .lam x t (← unproject p n body) info
  | 0, .app f a => if f.equal p then some a else none
  | _, _ => none

def checkImports : Elab.Command.CommandElabM Unit := do
  for (n, ref) in [(``Number,``plain),(``Point,``smallPoint),(``evenOdd,``parity),
                    (``SquareKit.Author.Valid,``validBound),(``checked,``checkPoint)] do
    unless ← compareDefs n ref do throwError "import changed {n}"

def projectionArgument (depth : Nat) (value : Lean.Expr) : Elab.Command.CommandElabM Lean.Expr := do
  let .defnInfo ref ← getConstInfo ``project | throwError "missing projection"
  let .lam _ _ (.app p (.bvar 0)) _ := ref.value | throwError "projection shape"
  let some inner := unproject p depth value | throwError "expected Fin.val"
  return inner

def inspect (src : String) (source target : Name) (permit : Bool) :
    Elab.Command.CommandElabM Unit := do
  let some r := recognize src | throwError "outside selector language"
  let .defnInfo bytes ← getConstInfo source | throwError "missing source"
  unless bytes.value.equal (.lit (.strVal (hex src))) do throwError "source mismatch"
  checkImports
  let .defnInfo d ← getConstInfo target | throwError "expected definition"
  unless d.levelParams.isEmpty && agrees d.type statement do throwError "statement mismatch"
  match r.observation with
  | .parity =>
    unless agrees d.value r.side.parityBody do throwError "parity body mismatch"
  | .value =>
    unless permit do throwError "projection unavailable"
    let inner ← projectionArgument 4 d.value
    unless agrees inner (twice .lam r.side.argument) do throwError "value body mismatch"
  logInfo "selector matches"
end SelectionTrial
