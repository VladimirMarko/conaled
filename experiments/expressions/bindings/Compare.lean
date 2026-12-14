import SingleInput

namespace LocalExample
open SquareKit.Author AuthorText SquareKit.DependentTheoryMaps Positions

abbrev traceOf := requirements user_lang user_wants Bool
abbrev Term := Expr user_lang Bool

example : traceOf false user_source = [(false,true)] := by decide

example : traceOf true (.var true) = [(true,true)] := rfl
example : traceOf false (.var true) = [(true,false)] := rfl

example : traceOf false user_bad = [] := by decide

example (σ : Bool → Term) :
    conflict user_lang user_status user_wants Bool Bool σ (traceOf false user_bad) = none := rfl

example (σ : Bool → Term) :
    ¬Permits user_lang user_rules Bool false (Expr.subst σ user_bad) := by
  intro h
  exact Bool.noConfusion (show false = true from (h.2 (0 : Fin 2)).1 rfl)

example (x : Bool) :
    conflict user_lang user_status user_wants Bool Bool (fun _ => user_source)
      (traceOf true (.var x)) = some (x,true) := rfl

example (x : Bool) :
    conflict user_lang user_status user_wants Bool Bool (fun _ => user_source)
      (traceOf false (.var x)) = none := rfl

example (σ : Bool → Term) (ρ : Bool → Bool) :
    meaningOf user_lang Bool user_act Bool ρ (Expr.subst σ user_bad) =
      meaningOf user_lang Bool user_act Bool (fun x => meaningOf user_lang Bool user_act Bool ρ (σ x))
        user_bad :=
  substitution user_lang Bool user_act Bool Bool ρ σ user_bad

end LocalExample
