import Applications.Optimization.Thinning

/-! A finite list is the scope of exclusion. Filtering precedes ranking.
A partial search can certify a feasible choice, with optimality only over
the examined prefix. -/
namespace Optimization.Joint
open Thinning

inductive Verdict (α : Type) where
  | found (choice : α)
  | excluded
  | unknown
  deriving DecidableEq, Repr

variable {α : Type} (xs : List α) (accept : α → Bool) (price : α → Nat) (fuel : Nat)

def search : Verdict α :=
  match argmin price ((xs.take fuel).filter accept) with
  | some x => .found x
  | none => if xs.length ≤ fuel then .excluded else .unknown

theorem found {x : α} (h : search xs accept price fuel = .found x) :
    x ∈ xs ∧ accept x = true ∧
    ∀ y ∈ xs.take fuel, accept y = true → price x ≤ price y := by
  unfold search at h
  split at h
  · rename_i he
    cases h
    obtain ⟨hm,hl⟩ := argmin_correct _ _ _ he
    obtain ⟨ht,ha⟩ := List.mem_filter.mp hm
    exact ⟨List.mem_of_mem_take ht,ha,fun y hy ay => hl (List.mem_filter.mpr ⟨hy,ay⟩)⟩
  · split at h <;> contradiction

theorem excluded :
    search xs accept price fuel = .excluded ↔
      xs.length ≤ fuel ∧ ∀ x ∈ xs, accept x = false := by
  unfold search
  constructor
  · intro h
    split at h
    · contradiction
    · rename_i he
      split at h
      · rename_i hf
        rw [argmin_eq_none_iff, List.take_of_length_le hf] at he
        exact ⟨hf,by simpa using List.filter_eq_nil_iff.mp he⟩
      · contradiction
  · rintro ⟨hf,hn⟩
    have h : xs.filter accept = [] := List.filter_eq_nil_iff.mpr (by simpa using hn)
    rw [List.take_of_length_le hf, h, (argmin_eq_none_iff _ _).mpr rfl]
    simp [hf]

end Optimization.Joint
