import Expand

namespace Auxiliary
open Lean AuthorSource SquareKit.Internal GraphArtifactEquality

/-! A permit selects one use. Every constant in the recovered value must already
have a source name, so no newly discovered helper can trigger more search. -/

structure Permit where
  site : List Side
  helper : Name

def externalTo (g : Globals) (n : Name) := decide (n ∉ g.map Prod.snd)

def fromSource (g : Globals) : E → Bool
  | .const n _ => decide (n ∈ g.map Prod.snd)
  | .app f x | .lam f x | .all f x => fromSource g f && fromSource g x
  | .sort _ | .bvar _ => true

def applyOne (g : Globals) (env : Snapshot) (p : Permit) (e : E) : Option E := do
  if externalTo g p.helper then
    let v ← select env p.helper
    if fromSource g v then expand p.helper v p.site none e else none
  else none

inductive Trace (g : Globals) (env : Snapshot) : List Permit → E → E → Prop where
  | nil : Trace g env [] x x
  | cons (out : externalTo g p.helper = true)
      (picked : select env p.helper = some v) (body : fromSource g v = true)
      (step : Replaces p.helper v p.site none x y)
      (rest : Trace g env ps y z) :
      Trace g env (p :: ps) x z

def follow (g : Globals) (env : Snapshot) : List Permit → E → Option E
  | [], e => some e
  | p :: ps, e => (applyOne g env p e).bind (follow g env ps)

theorem follow_sound {g env ps x y} (h : follow g env ps x = some y) :
    Trace g env ps x y := by
  induction ps generalizing x with
  | nil => cases h;exact .nil
  | cons p ps ih =>
    obtain ⟨z,eq,next⟩ := Option.bind_eq_some_iff.mp h
    unfold applyOne at eq
    split at eq
    · rename_i out
      obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp eq
      split at h
      · exact .cons out hv (by assumption) (expand_sound h) (ih next)
      · contradiction
    · contradiction

def test (g : Globals) (env : Snapshot) (ps : List Permit) (expected : AuthorSource.Term)
    (actual : Expr) : Bool :=
  match resolve g [] expected, CoreSyntax.Expr.ofLean actual with
  | some x, some y => decide (follow g env ps y = some x)
  | _, _ => false

theorem test_sound {g env ps expected actual} (ok : test g env ps expected actual = true) :
    ∃ x y, Resolves g [] expected x ∧ CoreSyntax.Expr.ofLean actual = some y ∧
      Trace g env ps y x := by
  unfold test at ok
  split at ok
  · exact ⟨_,_,resolve_sound (by assumption),by assumption,follow_sound (of_decide_eq_true ok)⟩
  · contradiction

end Auxiliary
