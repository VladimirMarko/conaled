import Changes

namespace SlotChecks
open SquareKit.Author AuthorText SquareKit.DependentTheoryMaps Positions

abbrev Term := Expr user_lang Bool
abbrev traceOf := requirements user_lang user_wants Bool false
abbrev inspect := conflict user_lang user_status user_wants Bool Bool
abbrev Fits := Permits user_lang user_rules Bool false
abbrev evaluate := meaningOf user_lang Bool user_act Bool

example : traceOf user_source = [(false,false),(true,true)] := by decide
example : requirement (traceOf user_source) false = some false := by decide
example : requirement (traceOf user_source) true = some true := by decide

example : ¬user_rules.Values user_accept := by
  intro h
  exact Bool.noConfusion (show false = true from (h false).1 trivial)

example : Fits (Expr.subst user_accept user_source) := user_admittedChange

example : ¬Fits (Expr.subst user_reject user_source) := by
  intro bad
  have h := (accepted_iff user_lang user_status user_wants Bool Bool user_reject false user_source).mp bad
  have no : problem Bool true true = none := user_why.symm.trans h.2
  contradiction

def repeated := user_bind Bool user_body (slot user_lang Bool false)

example : traceOf repeated = [(false,false),(false,true)] := by decide
example : requirement (traceOf repeated) false = some true := by decide
example : requirement (traceOf repeated) true = none := by decide

def unused (x : Bool) : Term := if x then user_forbidden else .var false

example : Fits (Expr.subst unused repeated) :=
  verified user_lang user_status user_wants Bool Bool unused false repeated
    (admitted user_lang user_status user_wants Bool false repeated rfl) (by decide)

example : ¬Fits (unused true) := by
  intro h
  exact Bool.noConfusion (show false = true from (h.2 (1 : Fin 2)).1 rfl)

example (σ : Bool → Term) : ¬Fits (Expr.subst σ user_forbidden) := by
  intro h
  have shape := ((accepted_iff user_lang user_status user_wants Bool Bool σ false user_forbidden).mp h).1
  exact Bool.noConfusion (show false = true from (shape.2 (1 : Fin 2)).1 rfl)

def captured := user_bind Bool
  (user_diff user_locals (user_diff user_locals (user_pick user_lhs) (user_pick user_rhs))
    (user_pick user_lhs)) (slot user_lang Bool true)

def stale (x : Bool) : Term := if x then .var true else user_forbidden

example : inspect stale (traceOf user_source) = some (false,false) := by decide
example : inspect stale (traceOf captured) = none := by decide
example : evaluate id captured ≠ evaluate id user_source := by decide

example : traceOf captured = [(true,true)] := by decide

example (env : Bool → Bool) :
    evaluate env (Expr.subst user_accept user_source) =
      evaluate (fun x => evaluate env (user_accept x)) user_source := user_interpretation env

example : inspect user_accept (traceOf repeated) = some (false,true) := by decide

example : traceOf (Expr.subst user_accept user_source) =
    [(false,false),(true,true),(true,true)] := by decide

abbrev labels : Labels user_lang Bool := fun s i => user_wants s i.val

example (σ τ : Bool → Term) :
    Fits (Expr.subst τ (Expr.subst σ user_source)) ↔
      Fits user_source ∧ Meets user_rules (· = true) σ (traceOf user_source) ∧
        Meets user_rules (· = true) τ
          ((traceOf user_source).flatMap (fun p => uses labels p.2 (σ p.1))) :=
  stages user_rules labels (· = true) (fun _ _ => rfl) σ τ false user_source

example (u : Term) :
    Fits (Expr.subst (Positions.replace false u) user_source) ↔ user_rules.Fits False u := by
  exact replace_iff (D := user_rules) labels (fun _ _ => rfl)
    (t := user_source) (b := false) user_ok false u

example (u : Term) :
    Fits (Expr.subst (Positions.replace true u) user_source) ↔ user_rules.Fits True u := by
  exact replace_iff (D := user_rules) labels (fun _ _ => rfl)
    (t := user_source) (b := false) user_ok true u

/-- Combining both red requests at the first occurrence changes the first reported variable. -/
example : inspect user_reject [(false,false),(true,true),(false,true)] = some (true,true) ∧
    inspect user_reject [(false,true),(true,true)] = some (false,true) := by decide

#eval traceOf repeated
#eval inspect user_accept (traceOf repeated)
#eval inspect user_accept (traceOf user_source)

end SlotChecks
