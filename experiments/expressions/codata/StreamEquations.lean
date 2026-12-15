import Applications.Progress.SpineMaps
import SquareKit.ProductStreams

/-! Recover a stream from observations of a state machine. -/

set_option autoImplicit false
set_option warningAsError true

namespace Progress
variable {S T A B : Type}

/-- The observable equations for a proposed behavior at every starting state. -/
def Describes (c : Coalgebra S A) (u : S → Stream' A) : Prop :=
  ∀ s, (u s).head = (c s).1 ∧ (u s).tail = u (c s).2

theorem describes_corec (c : Coalgebra S A) : Describes c (Stream'.corec' c) := by
  intro s
  rw [Stream'.corec'_eq c s, Stream'.head_cons, Stream'.tail_cons]
  exact ⟨rfl, rfl⟩

namespace Describes
open CategoryTheory CategoryTheory.Limits SquareKit.ProductStreams
noncomputable section

def machine (c : Progress.Coalgebra S A) : Endofunctor.Coalgebra (step A) where
  V := S
  str := prod.lift (↾fun s => (c s).1) (↾fun s => (c s).2)

variable {c : Progress.Coalgebra S A} {u : S → Stream' A}

def morphism (h : Describes c u) : machine c ⟶ functionCoalgebra A where
  f := ↾fun s n => (u s).get n
  h := by
    apply prod.hom_ext
    · simp only [step, prod.functor, Category.assoc, prod.map_fst, Category.comp_id,
        functionCoalgebra, prod.lift_fst, machine]
      exact ConcreteCategory.hom_ext _ _ fun s => (h s).1.symm
    · simp only [step, prod.functor, Category.assoc, prod.map_snd,
        functionCoalgebra, prod.lift_snd, machine, prod.lift_snd_assoc]
      exact ConcreteCategory.hom_ext _ _ fun s => (h s).2.symm

theorem unique (h : Describes c u) : u = Stream'.corec' c := by
  have eq := (functionFinal A).hom_ext h.morphism (describes_corec c).morphism
  exact congrArg (fun f : machine c ⟶ functionCoalgebra A => (fun s : S => f.f s : S → Stream' A)) eq

theorem comparison (h : Describes c u) :
    h.morphism ≫ functionComparison A = SquareKit.ProductStreams.unfold A (machine c) :=
  (final A).hom_ext _ _

end
end Describes

theorem corec_transport (c : Coalgebra S A) (d : Coalgebra T B)
    (f : S → T) (v : A → B)
    (square : ∀ s, d (f s) = (v (c s).1, f (c s).2)) (s : S) :
    Stream'.corec' d (f s) = Stream'.map v (Stream'.corec' c s) := by
  apply Stream'.take_theorem
  intro n
  rw [← SpineObservations.unfold_eq_take_corec, unfold_transport c d f v square,
    SpineObservations.unfold_eq_take_corec, Stream'.map_take]

end Progress

namespace Progress
variable {S A : Type}

/-- A state invariant indexed by time, with a separately chosen readout. -/
theorem at_time (c : Coalgebra S A) (state : Nat → S) (out : Nat → A)
    (square : ∀ i, c (state i) = (out i, state (i + 1))) (i : Nat) :
    (Stream'.corec' c (state 0)).get i = out i := by
  let clock : Coalgebra Nat A := fun n => (out n, n + 1)
  have law : Describes clock (fun n => (fun k => out (n + k) : Stream' A)) := by
    intro n
    refine ⟨rfl, ?_⟩
    change (fun k : Nat => out (n + (k + 1))) = (fun k => out (n + 1 + k))
    funext k
    rw [Nat.add_right_comm]
    simp [Nat.add_assoc]
  have h := corec_transport clock c state id square 0
  rw [← law.unique] at h
  rw [h]
  exact congrArg out (Nat.zero_add i)

theorem prefix_by_time (c : Coalgebra S A) (state : Nat → S) (out : Nat → A)
    (square : ∀ i, c (state i) = (out i, state (i + 1))) (n : Nat) :
    unfold c (state 0) n = (List.range n).map out := by
  rw [SpineObservations.unfold_eq_take_corec]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Stream'.take_succ', ih, at_time c state out square, List.range_succ, List.map_append]
    rfl
end Progress
