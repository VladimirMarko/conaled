import TwoInput

namespace TwoSlots
open AuthorText SquareKit.DependentTheoryMaps SquareKit.Author

abbrev Term := Expr user_lang

example (op : Bool) : user_lang.arity op = 2 := rfl
example : (user_lang.binds false (0 : Fin 2),user_lang.binds false (1 : Fin 2)) = (0,0) := rfl
example : (user_lang.binds true (0 : Fin 2),user_lang.binds true (1 : Fin 2)) = (2,0) := rfl

def binary {V : Type} (x y : Term V) : Term V :=
  .app false (Fin.cases (Expr.rename Sum.inr x)
    (Fin.cases (Expr.rename Sum.inr y) (fun i => nomatch i)))

def bothSlots (i j : Fin 2) (x : Fin 2 ⊕ Bool) (y : Bool) : Term Bool :=
  .app true (Fin.cases (binary (binary (.var (.inl i)) (.var (.inl j))) (.var x))
    (Fin.cases (.var (.inr y)) (fun k => nomatch k)))

example : user_source = bothSlots 0 1 (.inr false) true := rfl

def result (env : Bool → Bool) : Term Bool → Bool := meaningOf user_lang Bool user_act Bool env

example (env : Bool → Bool) :
    result env user_source = (env true && !(env false)) := by
  change user_plain (user_plain (env true) (user_invert (env true))) (env false) = _
  cases env true <;> cases env false <;> rfl

example : Expr.subst user_put user_source = bothSlots 0 1 (.inr true) false := by
  change Expr.app _ _ = Expr.app _ _
  congr 1
  funext i
  change Fin 2 at i
  fin_cases i
  · change Expr.app _ _ = Expr.app _ _
    congr 1
    funext j
    change Fin 2 at j
    fin_cases j
    · change Expr.app _ _ = Expr.app _ _
      congr 1
      funext k
      change Fin 2 at k
      fin_cases k <;> rfl
    · rfl
  · rfl

example : result id user_source ≠ result id (bothSlots 1 0 (.inr false) true) := by decide
example : result id user_source ≠ result id (bothSlots 0 1 (.inl 0) true) := by decide

example : ¬user_rules.Fits False user_forbidden := by
  intro h
  have no : false = true := (h.2 (1 : Fin 2)).1 rfl
  contradiction

def moved := policy user_lang user_status user_other

example : moved.Fits False user_forbidden :=
  (admitted user_lang user_status user_other Bool false user_forbidden user_yes).weaken False.elim

example {V W : Type} (σ : V → Term W) :
    moved.Values σ ↔ ∀ t, moved.Fits False t → moved.Fits False (Expr.subst σ t) :=
  Discipline.values_iff ⟨true, (0 : Fin 2), rfl⟩ σ

def loose := policy user_lang user_status (fun _ _ => false)

example {V W : Type} (σ : V → Term W) (t : Term V) (h : loose.Fits False t) :
    loose.Fits False (Expr.subst σ t) := by
  apply (Discipline.preserves_iff σ (D := loose)).mpr _ t h
  rintro ⟨s,i,r⟩
  exact Bool.noConfusion (show false = true from r)

example : ¬loose.Values (fun _ : Unit => user_source) := by
  intro h
  have e : false = true := (h ()).1 trivial
  contradiction

end TwoSlots
