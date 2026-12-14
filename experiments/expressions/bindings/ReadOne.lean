import OneInput

namespace OneSlot
open AuthorText SquareKit.DependentTheoryMaps SquareKit.Author

example : user_lang.arity false = 0 ∧ user_lang.arity true = 2 := ⟨rfl,rfl⟩
example : user_lang.binds true (0 : Fin 2) = 0 ∧ user_lang.binds true (1 : Fin 2) = 1 := ⟨rfl,rfl⟩

abbrev Term := Expr user_lang

def expected : Term Bool :=
  .app true (Fin.cases (.var (.inr false)) (Fin.cases (.var (.inl (0 : Fin 1))) (fun i => nomatch i)))

example : user_source = expected := rfl

def result (env : Bool → Bool) : Term Bool → Bool := meaningOf user_lang Bool user_act Bool env

example (env : Bool → Bool) : result env expected = env false := rfl

example (env : Bool → Bool) :
    result env (Expr.subst user_put expected) = true := user_safe env

example : ¬ user_rules.Fits False user_bad := by
  intro h
  have bad : false = true := (h.2 (0 : Fin 2)).1 rfl
  contradiction

example {V W : Type} (σ : V → Term W) :
    user_rules.Values σ ↔
      ∀ t, user_rules.Fits False t → user_rules.Fits False (Expr.subst σ t) :=
  Discipline.values_iff ⟨true, (0 : Fin 2), rfl⟩ σ

end OneSlot
