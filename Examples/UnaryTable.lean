import Mathlib.Data.Fintype.Option
import Examples.UnaryTransfer
import SquareKit.FiniteExplanation
import Mathlib.Data.Fintype.Prod

namespace UnaryBody
open SquareKit.FiniteGeneration
variable {I A B : Type}

abbrev Pair (A B : Type) := (A → A) × (B → B)

def step (a : Model I A) (b : Model I B) (letter : Option I) (v : Fin 1 → Pair A B) : Pair A B :=
  (a.step letter ∘ (v 0).1, b.step letter ∘ (v 0).2)

variable [Fintype I] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def table (a : Model I A) (b : Model I B) : Finset (Pair A B) :=
  generate (arity := fun _ => 1) (step a b) {(id,id)}

theorem mem_table (a : Model I A) (b : Model I B) (p : Pair A B) :
    p ∈ table a b ↔ ∃ w, (a.run w,b.run w) = p := by
  let words : Set (Pair A B) := {p | ∃ w, (a.run w,b.run w) = p}
  have k : Closed (arity := fun _ => 1) (step a b) words := by
    intro op v h
    obtain ⟨w,e⟩ := h 0
    exact ⟨op :: w, by unfold step; rw [← e];rfl⟩
  constructor
  · intro hp
    refine (least _ {(id,id)} words k).mpr ?_ hp
    intro y hy
    exact ⟨[],(Finset.mem_singleton.mp hy).symm⟩
  · rintro ⟨w,rfl⟩
    induction w with
    | nil => exact subset_generate _ _ (Finset.mem_singleton.mpr rfl)
    | cons op w ih =>
      exact closed (arity := fun _ => 1) (step a b) {(id,id)} op
        (fun _ => (a.run w,b.run w)) (fun _ => ih)

instance (R : A → B → Prop) [DecidableRel R] (a : Model I A) (b : Model I B)
    (f : A → A) (g : B → B) : Decidable (Valid R a b f g) := by
  unfold Valid
  infer_instance

def check (R : A → B → Prop) [DecidableRel R] (a : Model I A) (b : Model I B) : Bool := by
  exact decide (∀ p ∈ table a b, Valid R a b p.1 p.2)

theorem check_iff (R : A → B → Prop) [DecidableRel R] (a : Model I A) (b : Model I B) :
    check R a b = true ↔ Transfers R a b := by
  rw [check, decide_eq_true_eq, transfers_iff]
  constructor
  · exact fun h w => h _ ((mem_table a b _).mpr ⟨w,rfl⟩)
  · intro h p hp
    obtain ⟨w,rfl⟩ := (mem_table a b p).mp hp
    exact h w

end UnaryBody
