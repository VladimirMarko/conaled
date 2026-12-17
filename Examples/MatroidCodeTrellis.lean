import Applications.Matroid.CodeSyndrome
import Applications.Matroid.CodeTrellisWidth
import Examples.MatroidCodeMinors

/-! # Empty cuts, signed minors and a binary repetition trellis -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidCodeTrellis
open Applications.Matroid FieldPlucker CodeTrellis
open MatroidCodeMinors StrongCoefficientMatroid

theorem loop_state : Subsingleton (CodeState (toSubspace P).val S) := by
  rw [codeState_subsingleton_iff,← toSubspace_delete _ loop.not_isColoop,
    ← toSubspace_contractLoop _ loop]

theorem coloop_state : Subsingleton (CodeState (toSubspace P.dual).val S) := by
  rw [codeState_subsingleton_iff,← coloop_delete]
  exact toSubspace_contract P.dual coloop.isNonloop

theorem parallel_states :
    Nontrivial (CodeState (puncture (rowSpace columns) S) (remaining b)) := by
  rw [← not_subsingleton_iff_nontrivial,codeState_subsingleton_iff,parallel.1]
  exact parallel.2

abbrev Bit := ZMod 2
abbrev order := Equiv.refl (Fin 2)
abbrev first := beforeCut order 1

/-- The same parity check twice. -/
def checkPair : (Fin 2 → Bit) →ₗ[Bit] Bit × Bit :=
  let d : (Fin 2 → Bit) →ₗ[Bit] Bit :=
    { toFun := fun x ↦ x 0 - x 1
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply]; abel
      map_smul' := fun _ _ ↦ by simp [mul_sub] }
  d.prod d

abbrev repetition := checkPair.ker

theorem repetition_iff (x : Fin 2 → Bit) : x ∈ repetition ↔ x 0 = x 1 := by
  change (x 0 - x 1,x 0 - x 1) = ((0,0) : Bit × Bit) ↔ _
  simp [sub_eq_zero]

def repeatBit (a : Bit) : repetition := ⟨fun _ ↦ a,(repetition_iff _).mpr rfl⟩

theorem first_syndrome (a : Bit) :
    (syndromeEquiv repetition first checkPair rfl
      (codeState repetition first (repeatBit a))).val = (a,a) := by
  let x := fun _ : first ↦ a
  change checkPair (extendWord first x) = _
  have h0 : extendWord first x 0 = a := extendWord_val first x ⟨0,by change (0 : ℕ) < 1; decide⟩
  have h1 := extendWord_zero first x (i := 1) (by change ¬ (1 : ℕ) < 1; decide)
  change (extendWord first x 0 - extendWord first x 1,
    extendWord first x 0 - extendWord first x 1) = _
  rw [h0,h1,sub_zero]

def bitEquiv : Bit ≃ CodeState repetition first :=
  Equiv.ofBijective (fun a ↦ codeState repetition first (repeatBit a)) (by
    constructor
    · intro a b h
      have he := congrArg (fun s ↦ (syndromeEquiv repetition first checkPair rfl s).val) h
      rw [first_syndrome,first_syndrome] at he
      exact congrArg Prod.fst he
    intro s
    obtain ⟨x,rfl⟩ := codeState_surjective repetition first s
    have h : repeatBit (x.val 0) = x := by
      apply Subtype.ext
      funext j
      fin_cases j
      · rfl
      exact (repetition_iff _).mp x.property
    exact ⟨_,congrArg (codeState repetition first) h⟩)

theorem two_states : Nat.card ((canonical order repetition).State 1) = 2 := by
  rw [← show CodeState repetition first = (canonical order repetition).State 1 from rfl,
    ← Nat.card_congr bitEquiv,Nat.card_eq_fintype_card,ZMod.card]

theorem peak_two : (canonical order repetition).peak = 2 := by
  have h (i : Fin 3) (hi : i = 0 ∨ i = Fin.last 2) :
      Nat.card ((canonical order repetition).State i) = 1 := by
    let _ := endpoints order repetition i hi
    let _ : Nonempty ((canonical order repetition).State i) :=
      ⟨codeState repetition (beforeCut order i) 0⟩
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩
  refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
  · fin_cases i
    · exact (h 0 (.inl rfl)).le.trans (by decide)
    · exact two_states.le
    exact (h 2 (.inr rfl)).le.trans (by decide)
  apply two_states.ge.trans
  exact Finset.le_sup (f := fun i ↦ Nat.card ((canonical order repetition).State i))
    (Finset.mem_univ 1)

theorem minimal (T : CodeTrellis Bit 2) [∀ i, Finite (T.State i)] (h : T.Presents order repetition) :
    2 ≤ T.peak := peak_two.ge.trans (optimal order repetition T h)

/-- Both constant words are feasible at the final cut and occupy the
same state. The nonconstant word below is rejected separately. -/
theorem final_cut :
    let D := beforeCut order (Fin.last 2)
    Nontrivial (puncture repetition D) ∧ Subsingleton (CodeState repetition D) ∧
      observePrefix repetition D (fun i ↦ if i.val = 0 then 1 else 0) = none := by
  intro D
  have all (i : Fin 2) : i ∈ D := i.isLt
  refine ⟨?_,endpoints order repetition _ (.inr rfl),?_⟩
  · have h (a : Bit) : (fun _ : D ↦ a) ∈ puncture repetition D :=
      (mem_puncture _ _).mpr ⟨_,(repeatBit a).property,rfl⟩
    exact ⟨⟨⟨_,h 0⟩,⟨_,h 1⟩,fun he ↦ zero_ne_one
      (congrArg (fun x : puncture repetition D ↦ x.val ⟨0,all 0⟩) he)⟩⟩
  rw [observePrefix_none,← Set.not_nonempty_iff_eq_empty,continuations_nonempty,mem_puncture]
  rintro ⟨x,hx,he⟩
  have h0 : x 0 = 1 := congrFun he ⟨0,all 0⟩
  have h1 : x 1 = 0 := congrFun he ⟨1,all 1⟩
  exact one_ne_zero (h0.symm.trans (((repetition_iff x).mp hx).trans h1))

theorem two_sides (a : Bit) :
    (syndromeEquiv repetition firstᶜ checkPair rfl
      (complementState repetition first (bitEquiv a))).val = -(a,a) := by
  change (syndromeEquiv repetition firstᶜ checkPair rfl (complementState repetition first
    (codeState repetition first (repeatBit a)))).val = _
  rw [complementState_apply,syndrome_compl,first_syndrome]

theorem empty_path (C : Submodule Bit (Fin 0 → Bit)) :
    (canonical (Equiv.refl (Fin 0)) C).Accepts (Equiv.refl _) 0 ∧
    Subsingleton ((canonical (Equiv.refl (Fin 0)) C).State 0) :=
  ⟨(canonical_presents _ C _).mpr C.zero_mem,endpoints _ C _ (.inl rfl)⟩

end Examples.MatroidCodeTrellis
