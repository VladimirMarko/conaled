import Applications.Matroid.RestrictCoordinates

/-! # Inserting a distinguished label and complementing the remaining labels -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Set Coefficients Equiv

/-- Ground remaining after deletion or contraction. -/
abbrev remaining {E : Type*} (e : E) : Set E := {e}ᶜ

namespace PluckerCoordinates
variable {E F : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  {r s : ℕ} {e : E} {p : PluckerCoordinates F E (r+1)}

def Occurs (p : PluckerCoordinates F E (r+1)) (e : E) : Prop :=
  ∃ B, p.IsBase B ∧ e ∈ B

private theorem drop_label {B : Set E} (hb : p.IsBase B) (he : e ∈ B) :
    ∃ x : Fin r → remaining e, Subtype.val '' range x = B \ {e} ∧
      p (Fin.cons e (Subtype.val ∘ x)) ≠ 0 := by
  obtain ⟨y,rfl,hy⟩ := hb
  obtain ⟨i,rfl⟩ := he
  have hi := p.injective_of_ne_zero hy
  have hd := range_delete hi i
  let x : Fin r → remaining (y i) := fun j ↦ ⟨y (i.succAbove j),fun h ↦
    Fin.succAbove_ne i j (hi h)⟩
  refine ⟨x,(range_comp Subtype.val x).symm.trans hd,?_⟩
  apply p.nonzero_of_range_eq _ hy
  · rw [Fin.range_cons,show Subtype.val ∘ x = y ∘ i.succAbove from rfl,hd,
      insert_sdiff_self_of_mem (mem_range_self i)]
  apply Fin.cons_injective_of_injective _ (hi.comp Fin.succAbove_right_injective)
  rw [hd]
  exact fun h ↦ h.2 rfl

/-- Put the removed label at position zero. -/
def insertAt (p : PluckerCoordinates F E (r+1)) (e : E) (h : p.Occurs e) :
    PluckerCoordinates F (remaining e) r where
  toFun x := p (Fin.cons e (Subtype.val ∘ x))
  nonzero := by
    obtain ⟨B,hb,he⟩ := h
    obtain ⟨x,_,hx⟩ := drop_label hb he
    exact ⟨x,hx⟩
  repeated x i j hij he := p.repeated _ i.succ j.succ (Fin.succ_inj.ne.mpr hij) (by simp [he])
  swap x i j hij := by
    rw [← p.swap _ i.succ j.succ (Fin.succ_inj.ne.mpr hij)]
    congr 1
    funext k
    cases k using Fin.cases with
    | zero => simp [swap_apply_def,Ne.symm (Fin.succ_ne_zero _)]
    | succ k => simp [(Fin.succ_injective r).swap_apply]

@[simp] theorem insertAt_apply (h : p.Occurs e) (x : Fin r → remaining e) :
    p.insertAt e h x = p (Fin.cons e (Subtype.val ∘ x)) := rfl

theorem insertAt_isBase (h : p.Occurs e) (B : Set (remaining e)) :
    (p.insertAt e h).IsBase B ↔ p.IsBase (insert e (Subtype.val '' B)) := by
  constructor
  · rintro ⟨x,rfl,hx⟩
    exact ⟨Fin.cons e (Subtype.val ∘ x),by rw [Fin.range_cons,range_comp],hx⟩
  intro hb
  obtain ⟨x,hx,hp⟩ := drop_label hb (mem_insert _ _)
  have hn : e ∉ Subtype.val '' B := by
    rintro ⟨b,_,he⟩
    exact b.property he
  rw [show insert e (Subtype.val '' B) \ {e} = Subtype.val '' B by grind] at hx
  exact ⟨x,image_injective.mpr Subtype.val_injective hx,hp⟩

namespace SignedComplement

/-- Isolate the first slot before comparing two orders. -/
private def splitFirst (r s : ℕ) : (Fin (r+1) ⊕ Fin s) ≃ PUnit.{1} ⊕ (Fin r ⊕ Fin s) :=
  let w := (finSuccEquiv r).trans ((optionEquivSumPUnit _).trans (sumComm _ _))
  (sumCongr w (Equiv.refl _)).trans (sumAssoc _ _ _)

open Classical in
def extendOrder (e : E) (a : (Fin r ⊕ Fin s) ≃ remaining e) : (Fin (r+1) ⊕ Fin s) ≃ E :=
  (splitFirst r s).trans ((sumCongr (Equiv.refl _) a).trans
    ((sumComm _ _).trans ((optionEquivSumPUnit _).symm.trans (optionSubtypeNe e))))

variable (a d : (Fin r ⊕ Fin s) ≃ remaining e)

theorem extendOrder_left :
    extendOrder e d ∘ Sum.inl = Fin.cons e (Subtype.val ∘ d ∘ Sum.inl) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => rfl

theorem extendOrder_right :
    extendOrder e d ∘ Sum.inr = Subtype.val ∘ d ∘ Sum.inr := rfl

theorem orientation_extendOrder :
    orientation (F := F) (extendOrder e a) (extendOrder e d) = orientation a d := by
  unfold orientation
  congr 1
  let σ := d.trans a.symm
  have he := Perm.sign_eq_sign_of_equiv ((extendOrder e d).trans (extendOrder e a).symm)
    (sumCongr (Equiv.refl PUnit) σ) (splitFirst r s) (by
      intro i
      simp only [extendOrder,Equiv.trans_apply,Equiv.symm_trans_apply,
        Equiv.symm_apply_apply]
      cases splitFirst r s i <;> simp [σ])
  simpa [Perm.sign_sumCongr] using he

end SignedComplement

open SignedComplement

theorem Occurs.spans_complement (h : p.Occurs e) (a : (Fin r ⊕ Fin s) ≃ remaining e) :
    (p.signedComplement (extendOrder e a)).Spans (remaining e) := by
  obtain ⟨B,hb,he⟩ := h
  exact ⟨Bᶜ,compl_subset_compl.mpr (singleton_subset_iff.mpr he),
    (signedComplement_isBase _ _ _).mpr (by rwa [compl_compl])⟩

/-- The two signed tuples agree exactly if the reference order also
inserts the distinguished element in the first position. -/
theorem signedComplement_insertAt (h : p.Occurs e) (a : (Fin r ⊕ Fin s) ≃ remaining e) :
    (p.insertAt e h).signedComplement a =
      (p.signedComplement (extendOrder e a)).restrictTo _ (h.spans_complement a) := by
  apply ext_injective
  intro x hx
  obtain ⟨d,rfl⟩ := complete_right a hx
  rw [signedComplement_apply,restrictTo_apply,← extendOrder_right,
    signedComplement_apply,extendOrder_left,orientation_extendOrder]
  rfl

variable [Finite E]

theorem Occurs.order (h : p.Occurs e) :
    ∃ s, Nonempty ((Fin r ⊕ Fin s) ≃ remaining e) := by
  let _ := Fintype.ofFinite (remaining e)
  exact ⟨Fintype.card (remaining e) - r,⟨Fintype.equivOfCardEq
    (by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
      Nat.add_sub_of_le (p.insertAt e h).rank_le_card])⟩⟩

theorem Bounded.insertAt {m : ℕ} (hp : p.Bounded m) (h : p.Occurs e) :
    (p.insertAt e h).Bounded m := by
  obtain ⟨s,⟨a⟩⟩ := h.order
  rw [← signedComplement_bounded_iff _ a,signedComplement_insertAt]
  exact (hp.signedComplement _).restrictTo _

theorem Weak.insertAt (hp : p.Weak) (h : p.Occurs e) :
    (p.insertAt e h).Weak := by
  obtain ⟨s,⟨a⟩⟩ := h.order
  rw [← signedComplement_weak_iff _ a,signedComplement_insertAt]
  exact (hp.signedComplement _).restrictTo _

theorem Strong.insertAt (hp : p.Strong) (h : p.Occurs e) :
    (p.insertAt e h).Strong :=
  (bounded_rank_succ_iff _).mp ((hp.bounded _).insertAt h)

end PluckerCoordinates
end Applications.Matroid
