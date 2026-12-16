import Applications.Matroid.MaskedExchange
import Applications.Optimization.Basic

/-! # Minimum changes in finite delta-matroids -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid
open Set Optimization
open scoped symmDiff
variable {E : Type*} {F : Set E → Prop} {B T : Set E}

/-- The feasible changes from S. -/
def twist (F : Set E → Prop) (S D : Set E) : Prop := F (S ∆ D)

theorem IsDeltaMatroid.twist_delta (h : IsDeltaMatroid F) (S : Set E) :
    IsDeltaMatroid (twist F S) := by
  constructor
  · obtain ⟨T,ht⟩ := h.1
    exact ⟨S ∆ T,by rwa [twist,symmDiff_symmDiff_cancel_left]⟩
  intro A B ha hb e he
  have hd : (S ∆ A) ∆ (S ∆ B) = A ∆ B := by ext; grind
  obtain ⟨f,hf,ht⟩ := h.2 (S := S ∆ A) (T := S ∆ B) ha hb e (by rwa [hd])
  exact ⟨f,by rwa [hd] at hf,by rwa [twist,← symmDiff_assoc]⟩

variable [Finite E]

namespace IsDeltaMatroid
variable (h : IsDeltaMatroid F)
include h

private theorem exists_minimum :
    ∃ B, B ∈ minimizers {D | F D} ncard := by
  obtain ⟨B,hb,hm⟩ := Set.exists_min_image {D | F D} ncard (Set.toFinite _) h.1
  exact ⟨B,hb,fun C hc ↦ hm C hc⟩

/-- From a smallest member toward any feasible target, withdrawing
a label forces a swap that preserves minimum cardinality. -/
theorem exchange_minimum (hb : B ∈ minimizers {D | F D} ncard) (ht : F T) (e : E) (he : e ∈ B \ T) :
    ∃ f ∈ T \ B, insert f (B \ {e}) ∈ minimizers {D | F D} ncard := by
  obtain ⟨f,hf,hu⟩ := h.2 (S := B) hb.1 ht e (Or.inl he)
  have hl : B.ncard ≤ (B ∆ {e,f}).ncard := hb.2 (show B ∆ {e,f} ∈ {D | F D} from hu)
  have hn : f ∉ B := by
    intro hm
    exact (ncard_lt_ncard (show B ∆ {e,f} ⊂ B from ⟨by grind,by grind⟩)).not_ge hl
  have heq : B ∆ {e,f} = insert f (B \ {e}) := by ext; grind
  rw [heq] at hu
  refine ⟨f,by grind,hu,?_⟩
  intro C hc
  change (insert f (B \ {e})).ncard ≤ C.ncard
  rw [ncard_insert_of_notMem (by grind),ncard_sdiff_singleton_add_one he.1]
  exact hb.2 hc

theorem contains_minimum (ht : F T) :
    ∃ B, B ∈ minimizers {D | F D} ncard ∧ B ⊆ T := by
  obtain ⟨B,hb,hm⟩ := Set.exists_min_image (minimizers {D | F D} ncard)
    (fun B ↦ (B \ T).ncard) (Set.toFinite _) h.exists_minimum
  refine ⟨B,hb,?_⟩
  intro e he
  by_contra hn
  obtain ⟨f,hf,hu⟩ := h.exchange_minimum hb ht e ⟨he,hn⟩
  exact (ncard_lt_ncard (show insert f (B \ {e}) \ T ⊂ B \ T from
    ⟨by grind,fun hs ↦ by have := hs (show e ∈ B \ T from ⟨he,hn⟩); grind⟩)).not_ge (hm _ hu)

noncomputable def lowerPresentation : BasisPresentation E where
  ground := univ
  finite_ground := Set.toFinite _
  IsBase B := B ∈ minimizers {D | F D} ncard
  exists_base := h.exists_minimum
  exchange _ _ hb hc e he := h.exchange_minimum hb hc.1 e he
  subset_ground _ _ := subset_univ _

/-- The lower matroid of the twist at S, on all labels including loops. -/
noncomputable def changeMatroid (S : Set E) : _root_.Matroid E :=
  (h.twist_delta S).lowerPresentation.matroid

theorem changeMatroid_ground (S : Set E) : (h.changeMatroid S).E = univ := rfl

theorem changeMatroid_isBase (S D : Set E) :
    (h.changeMatroid S).IsBase D ↔ D ∈ minimizers {U | F (S ∆ U)} ncard := Iff.rfl

theorem exists_change_base (S T : Set E) (ht : F T) :
    ∃ B, (h.changeMatroid S).IsBase B ∧ B ⊆ S ∆ T :=
  (h.twist_delta S).contains_minimum (T := S ∆ T) (by
    rwa [twist,symmDiff_symmDiff_cancel_left])

end IsDeltaMatroid

/-- The two hypotheses needed for signed optimization, with all labels
retained. Every basis gives a feasible change and every feasible change spans. -/
def IsChangeMatroid (F : Set E → Prop) (S : Set E) (M : _root_.Matroid E) : Prop :=
  M.E = univ ∧ (∀ B, M.IsBase B → F (S ∆ B)) ∧
    ∀ T, F T → ∃ B, M.IsBase B ∧ B ⊆ S ∆ T

omit [Finite E] in
theorem IsDeltaMatroid.of_changeMatroids
    (hm : ∀ S, ∃ M, IsChangeMatroid F S M) : IsDeltaMatroid F := by
  constructor
  · obtain ⟨M,_,hf,_⟩ := hm ∅
    obtain ⟨B,hb⟩ := M.exists_isBase
    exact ⟨_,hf B hb⟩
  intro S T hs ht e he
  by_cases ha : F (S ∆ {e})
  · exact ⟨e,he,by simpa using ha⟩
  obtain ⟨M,_,hf,hc⟩ := hm (S ∆ {e})
  obtain ⟨B,hb,hu⟩ := hc S hs
  rw [symmDiff_symmDiff_self'] at hu
  have hn (D) (hd : M.IsBase D) : D.Nonempty := by
    by_contra! hd'
    rw [hd'] at hd
    have hz := hf ∅ hd
    rw [show (S ∆ {e}) ∆ ∅ = S ∆ {e} by ext; grind] at hz
    exact ha hz
  have hB : B = {e} := (hn B hb).subset_singleton_iff.mp hu
  obtain ⟨C,hc',hd⟩ := hc T ht
  have hc1 := hc'.encard_eq_encard_of_isBase hb
  rw [hB,encard_singleton,encard_eq_one] at hc1
  obtain ⟨f,rfl⟩ := hc1
  refine ⟨f,by grind,?_⟩
  rw [show S ∆ {e,f} = (S ∆ {e}) ∆ {f} by ext; grind]
  exact hf {f} hc'

theorem IsDeltaMatroid.isChangeMatroid (h : IsDeltaMatroid F) (S : Set E) :
    IsChangeMatroid F S (h.changeMatroid S) :=
  ⟨rfl,fun _ hb ↦ ((h.changeMatroid_isBase _ _).mp hb).1,h.exists_change_base S⟩

theorem isDeltaMatroid_iff_changeMatroids :
    IsDeltaMatroid F ↔ ∀ S, ∃ M, IsChangeMatroid F S M :=
  ⟨fun h S ↦ ⟨_,h.isChangeMatroid S⟩,IsDeltaMatroid.of_changeMatroids⟩

theorem IsChangeMatroid.isBase_iff {S : Set E} {M : _root_.Matroid E}
    (h : IsChangeMatroid F S M) (D : Set E) :
    M.IsBase D ↔ D ∈ minimizers {U | F (S ∆ U)} ncard := by
  have aux (U : Set E) (hu : F (S ∆ U)) : ∃ B, M.IsBase B ∧ B ⊆ U := by
    have he := h.2.2 _ hu
    rwa [symmDiff_symmDiff_cancel_left] at he
  constructor
  · intro hd
    refine ⟨h.2.1 D hd,?_⟩
    intro U hu
    obtain ⟨B,hb,hs⟩ := aux U hu
    change D.ncard ≤ U.ncard
    rw [KrasnerRecovery.base_ncard _ hd,← KrasnerRecovery.base_ncard _ hb]
    exact ncard_le_ncard hs
  rintro ⟨hd,hm⟩
  obtain ⟨B,hb,hs⟩ := aux D hd
  have he : D.ncard ≤ B.ncard := hm (show B ∈ {U | F (S ∆ U)} from h.2.1 B hb)
  rwa [← eq_of_subset_of_ncard_le hs he]

theorem IsChangeMatroid.unique {S : Set E} {M N : _root_.Matroid E}
    (hm : IsChangeMatroid F S M) (hn : IsChangeMatroid F S N) : M = N :=
  _root_.Matroid.ext_isBase (hm.1.trans hn.1.symm)
    fun B _ ↦ (hm.isBase_iff B).trans (hn.isBase_iff B).symm

theorem isDeltaMatroid_iff_minimum_changes :
    IsDeltaMatroid F ↔ ∀ S : Set E, ∃ M : _root_.Matroid E, M.E = univ ∧
      (∀ D, M.IsBase D ↔ D ∈ minimizers {U | F (S ∆ U)} ncard) ∧
      ∀ T, F T → ∃ B, M.IsBase B ∧ B ⊆ S ∆ T := by
  refine ⟨fun h S ↦ ⟨_,h.changeMatroid_ground S,h.changeMatroid_isBase S,h.exists_change_base S⟩,?_⟩
  intro hm
  apply IsDeltaMatroid.of_changeMatroids
  intro S
  obtain ⟨M,hg,hb,hc⟩ := hm S
  exact ⟨M,hg,fun B h ↦ ((hb B).mp h).1,hc⟩

end Applications.Matroid
