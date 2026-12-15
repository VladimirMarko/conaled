import Reader
import SquareKit.Internal.CoreSymbols

namespace Occurrence
open Lean AuthorSource SquareKit.Internal

abbrev Request := E → Option E

def checkTerm (request : Request) (g : Globals) (t : AuthorSource.Term) (actual : Lean.Expr) : Bool :=
  match (resolve g [] t).bind request with
  | none => false
  | some e => decide (CoreSyntax.Expr.ofLean actual = some e)

theorem checked {r g t a} (h : checkTerm r g t a = true) :
    ∃ e p, Resolves g [] t e ∧ r e = some p ∧ CoreSyntax.Expr.ofLean a = some p := by
  unfold checkTerm at h
  split at h
  · contradiction
  next p hp =>
    obtain ⟨e, he, ep⟩ := Option.bind_eq_some_iff.mp hp
    exact ⟨e,p,resolve_sound he,ep,of_decide_eq_true h⟩

theorem unique {r g t a b} (h : checkTerm r g t a = true) (k : checkTerm r g t b = true) :
    CoreSyntax.Expr.ofLean a = CoreSyntax.Expr.ofLean b := by
  obtain ⟨e,p,he,hp,ha⟩ := checked h
  obtain ⟨d,q,hd,hq,hb⟩ := checked k
  have same := Option.some.inj ((he.complete .nil).symm.trans (hd.complete .nil))
  cases same
  rw [ha,hb,← hp,← hq]

def choice (name : Name) (us : List Level) : Name × List Level :=
  let z := Level.zero
  let s := Level.succ z
  match name with
  | `SquareKit.Author.noneAtS => (`SquareKit.Author.eliminateNone, [z])
  | `SquareKit.Author.noneAtL => (`SquareKit.Author.eliminateNone, [s])
  | `SquareKit.Author.pairAtSL => (`SquareKit.Author.pairAt, [z,s])
  | `SquareKit.Author.pairAtLS => (`SquareKit.Author.pairAt, [s,z])
  | `SquareKit.Author.pickAtSL => (`SquareKit.Author.pickAt, [z,s])
  | `SquareKit.Author.pickAtLS => (`SquareKit.Author.pickAt, [s,z])
  | `SquareKit.Author.liftAtSS => (`SquareKit.Author.viaLift, [z,z])
  | `SquareKit.Author.liftAtSL => (`SquareKit.Author.viaLift, [z,s])
  | _ => (name, us)

def explicit : Request := fun e => some (e.mapSymbols ⟨id, choice⟩)

def sortOf (ctx : List E) : E → Option Level
  | .bvar i => match ctx[i]? with
    | some (.const `SquareKit.Author.Small []) => some .zero
    | some (.const `SquareKit.Author.Large []) => some (.succ .zero)
    | _ => none
  | .const `SquareKit.Author.Small [] => some (.succ .zero)
  | _ => none

def predict (ctx args : List E) : E → Option E
  | .app f a => return .app (← predict ctx (a :: args) f) (← predict ctx [] a)
  | .lam d b => return .lam (← predict ctx [] d) (← predict (d :: ctx) [] b)
  | .all d b => return .all (← predict ctx [] d) (← predict (d :: ctx) [] b)
  | .const n us => do
    if n = `SquareKit.Author.eliminateNone then
      let .lam d b :: _ := args | none
      return .const n [← sortOf (d :: ctx) b]
    if n = `SquareKit.Author.pairAt ∨ n = `SquareKit.Author.pickAt then
      let a :: b :: _ := args | none
      return .const n [← sortOf ctx a, ← sortOf ctx b]
    if n = `SquareKit.Author.viaLift then none else some (.const n us)
  | e => some e

/-- The same selected intermediate universe under two binder names. -/
def liftField (binder : Name) : Lean.Expr :=
  .lam binder (.const `SquareKit.Author.Small [])
    (.app (.const `SquareKit.Author.viaLift [.zero, .succ .zero]) (.bvar 0)) .default

theorem renamed :
    CoreSyntax.Expr.ofLean (liftField `A) = CoreSyntax.Expr.ofLean (liftField `B) := by
  let g : Globals := [("Small", `SquareKit.Author.Small), ("liftAtSL", `SquareKit.Author.liftAtSL)]
  let t : AuthorSource.Term := .lam "A" (.ref "Small") (.app (.ref "liftAtSL") (.ref "A"))
  exact unique (r := explicit) (g := g) (t := t)
    (a := liftField `A) (b := liftField `B) (by decide +revert) (by decide +revert)

end Occurrence
