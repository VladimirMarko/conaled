import Examples.BindingLibrary
import SquareKit.DependentTheoryMaps.SlotRequirements

namespace SquareKit.Author
open DependentTheoryMaps Positions

abbrev DemandsOn (V : Type) := List (V × Bool)
abbrev Failure (V : Type) := Option (V × Bool)
def clear (V : Type) : Failure V := none
def problem (V : Type) (v : V) (b : Bool) : Failure V := some (v,b)

def requirements (S : Binding) (r : S.Symbol → Nat → Bool) (V : Type) (b : Bool)
    (t : Raw S V) : DemandsOn V :=
  uses (S := S) (fun s i => r s i.val) b t

/-- First failing replacement in the supplied order. Check the source separately. -/
def conflict (S : Binding) (v : S.Symbol → Bool) (r : S.Symbol → Nat → Bool)
    (V W : Type) (σ : V → Raw S W) (l : DemandsOn V) : Failure V :=
  l.find? (fun p => !(fitsTest S v r W p.2 (σ p.1)))

section
variable (S : Binding) (v : S.Symbol → Bool) (r : S.Symbol → Nat → Bool) (V W : Type)
  (σ : V → Raw S W)

theorem clear_iff (l : DemandsOn V) :
    conflict S v r V W σ l = clear V ↔ Meets (policy S v r) (· = true) σ l := by
  simp [conflict,clear,List.find?_eq_none,reflection,Permits,Meets]

theorem accepted_iff (b : Bool) (t : Raw S V) :
    Permits S (policy S v r) W b (replaceAll S V W σ t) ↔
      Permits S (policy S v r) V b t ∧
        conflict S v r V W σ (requirements S r V b t) = clear V := by
  rw [clear_iff]
  exact exact_subst (policy S v r) (fun s i => r s i.val) (· = true) (fun _ _ => rfl) σ b t

theorem verified (b : Bool) (t : Raw S V) (h : Permits S (policy S v r) V b t)
    (k : conflict S v r V W σ (requirements S r V b t) = clear V) :
    Permits S (policy S v r) W b (replaceAll S V W σ t) :=
  (accepted_iff S v r V W σ b t).mpr ⟨h,k⟩

theorem conflict_iff (l : DemandsOn V) (x : V) (b : Bool) :
    conflict S v r V W σ l = problem V x b ↔
      ¬Permits S (policy S v r) W b (σ x) ∧
        ∃ left right, l = left ++ (x,b) :: right ∧
          Meets (policy S v r) (· = true) σ left := by
  rw [conflict,problem,List.find?_eq_some_iff_append]
  have test (q : Bool) (u : Raw S W) : fitsTest S v r W q u = false ↔
      ¬Permits S (policy S v r) W q u := by
    rw [← reflection]
    simp
  simp only [Bool.not_eq_true',Bool.not_not,test,reflection,Meets,Permits]

end
end SquareKit.Author
