import Expand

namespace PolicySearch
open LanguageWitnesses IndexedCompositional SquareKit.IndexedCompositional
open PrefixTrial

/-- A caller can read the marked result repeatedly, but cannot read the state. -/
theorem context {n : Nat} {j : Index Bool} {X : Index Bool → Type*}
    (t : Body (More (Amb U,n) X) j) (ρ : Assignment X) (inner : WitnessTrie U n) :
    Term.fold targetAlgebra (fun k x => match x with
      | .newest => pulse.tag inner
      | .other y => ρ k y) t =
    Term.fold targetAlgebra (fun k x => match x with
      | .newest => sticky.tag inner
      | .other y => ρ k y) t := by
  have eq : pulse.tag inner = sticky.tag inner := by
    apply (marked_eq inner pulse.nullable pulse.next pulse.start
      sticky.nullable sticky.next sticky.start).mpr
    intro w _ h
    exact (agree_iff _ _ _).mp hidden w ((recognizes w).mpr ((Decision.test_correct _).mp h))
  rw [eq]

def flipped : Monitor Bool (Fin 3) := ⟨⟨fun _ => true,Pulse.move⟩,0⟩

private theorem empty_failure : agree zeros pulse flipped = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  exact absurd ((agree_iff _ _ _).mp e [] rfl) (by decide)

def cloned : Monitor Bool (Fin 3 × Bool) :=
  ⟨⟨fun q => Pulse.choose q.1,fun q i => (Pulse.move q.1 i,!q.2)⟩,(0,false)⟩

theorem trace (w : Bits) : pulse.answer w = cloned.answer w := by
  have h : (w.foldl cloned.next cloned.start).1 = w.foldl pulse.next pulse.start := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w i ih =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact congrArg (fun q => Pulse.move q i) ih
  exact congrArg Pulse.choose h.symm

private theorem different_memory :
    (cloned.next cloned.start true).2 ≠ cloned.start.2 := by decide

end PolicySearch
