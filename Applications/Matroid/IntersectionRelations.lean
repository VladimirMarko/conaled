import Applications.Matroid.Krasner
import Applications.Matroid.TermSupport

/-! # Relation supports as circuit and cocircuit intersections -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid
open Set Coefficients
variable {E : Type*} {M : _root_.Matroid E} {C K : Set E} {e : E}

/-- Extend a circuit with one label removed to a basis that exhibits
the original circuit as fundamental. -/
theorem exists_fundCircuit (hc : M.IsCircuit C) (he : e ∈ C) :
    ∃ B, M.IsBase B ∧ e ∉ B ∧ C = M.fundCircuit e B := by
  obtain ⟨B,hb,hs⟩ := (hc.sdiff_singleton_isBasis he).indep.exists_isBase_superset
  have hsub : C ⊆ insert e B := by
    intro f hf
    by_cases h : f = e
    · exact Or.inl h
    exact Or.inr (hs ⟨hf,h⟩)
  exact ⟨B,hb,fun h ↦ hc.not_indep (hb.indep.subset
    (hsub.trans (insert_subset h Subset.rfl))),hc.eq_fundCircuit_of_subset hb.indep hsub⟩

theorem exists_fundCocircuit (hk : M.IsCocircuit K) (he : e ∈ K) :
    ∃ D, M.IsBase D ∧ e ∈ D ∧ K = M.fundCocircuit e D := by
  obtain ⟨A,ha,hn,hk'⟩ := exists_fundCircuit hk.isCircuit he
  refine ⟨M.E \ A,ha.compl_isBase_of_dual,⟨hk.subset_ground he,hn⟩,?_⟩
  have hs : A ⊆ M.E := ha.subset_ground
  rw [_root_.Matroid.fundCocircuit,_root_.Matroid.dual_ground,sdiff_sdiff_cancel_left hs,hk']

namespace PluckerCoordinates
variable {F : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F] {n : ℕ}
  {p : PluckerCoordinates F E (n+1)} {x : Fin (n+2) → E} {y : Fin n → E}

/-- Any supported pivot identifies all contributing labels with one
fundamental intersection. No nullity assumption is needed. -/
theorem termSupport_eq_inter (hs : ∀ B, M.IsBase B ↔ p.IsBase B)
    (hx : Function.Injective x) (he : e ∈ p.termSupport x y) :
    p.termSupport x y = M.fundCircuit e (range x \ {e}) ∩
      M.fundCocircuit e (insert e (range y)) := by
  obtain ⟨hex,hb,hd⟩ := (p.mem_termSupport_iff x y hx e).mp he
  have hne : e ∉ range y := by
    rw [← Fin.range_cons,p.isBase_range] at hd
    exact (Fin.cons_injective_iff.mp (p.injective_of_ne_zero hd)).1
  have hpiv : e ∈ insert e (range y) \ (range x \ {e}) := by simp
  ext f
  rw [KrasnerRecovery.mem_exchange_inter_iff ((hs _).mpr hb) ((hs _).mpr hd) hpiv]
  by_cases hfe : f = e
  · subst f
    exact iff_of_true he (Or.inl rfl)
  rw [p.mem_termSupport_iff x y hx, or_iff_right hfe,hs,hs,insert_sdiff_self_of_mem hex,
    ← insert_sdiff_singleton_comm hfe, insert_sdiff_self_of_notMem hne]
  constructor
  · rintro ⟨hf,h₁,h₂⟩
    have hfy : f ∉ range y := by
      rw [← Fin.range_cons,p.isBase_range] at h₂
      exact (Fin.cons_injective_iff.mp (p.injective_of_ne_zero h₂)).1
    exact ⟨⟨⟨hf,hfe⟩,by simp [hfe,hfy]⟩,h₁,h₂⟩
  · exact fun h ↦ ⟨h.1.1.1,h.2⟩

theorem termSupport_intersection (hs : ∀ B, M.IsBase B ↔ p.IsBase B)
    (hx : Function.Injective x) (hn : (p.termSupport x y).Nonempty) :
    ∃ C K, M.IsCircuit C ∧ M.IsCocircuit K ∧ p.termSupport x y = C ∩ K := by
  obtain ⟨z,hz⟩ := hn
  obtain ⟨_,hb,hd⟩ := (p.mem_termSupport_iff x y hx z).mp hz
  have hD := (hs _).mpr hd
  exact ⟨_,_,((hs _).mpr hb).fundCircuit_isCircuit (hD.subset_ground (mem_insert z _))
    (by simp),_root_.Matroid.fundCocircuit_isCocircuit (mem_insert z _) hD,
    termSupport_eq_inter hs hx hz⟩

/-- Every nonempty intersection occurs. The chosen label is the head
of the long tuple and is removed from a basis to form the short tuple. -/
theorem realize_intersection (hs : ∀ B, M.IsBase B ↔ p.IsBase B)
    (hc : M.IsCircuit C) (hk : M.IsCocircuit K) (hn : (C ∩ K).Nonempty) :
    ∃ (x : Fin (n+2) → E) (y : Fin n → E), Function.Injective x ∧
      Function.Injective y ∧ p.termSupport x y = C ∩ K := by
  obtain ⟨z,hzc,hzk⟩ := hn
  obtain ⟨B,hb,hzb,he⟩ := exists_fundCircuit hc hzc
  obtain ⟨D,hd,hzd,he'⟩ := exists_fundCocircuit hk hzk
  obtain ⟨v,rfl,hv⟩ := (hs _).mp hb
  obtain ⟨w,rfl,hw⟩ := (hs _).mp hd
  obtain ⟨i,rfl⟩ := hzd
  let x : Fin (n+2) → E := Fin.cons (w i) v
  let y := w ∘ i.succAbove
  have hx : Function.Injective x :=
    Fin.cons_injective_of_injective hzb (p.injective_of_ne_zero hv)
  have hy := (p.injective_of_ne_zero hw).comp (Fin.succAbove_right_injective (p := i))
  have hxB : range x \ {w i} = range v := by
    rw [show x = Fin.cons (w i) v from rfl, Fin.range_cons,insert_sdiff_self_of_notMem hzb]
  have hyD : insert (w i) (range y) = range w := by
    rw [show y = w ∘ i.succAbove from rfl, range_delete (p.injective_of_ne_zero hw),
      insert_sdiff_self_of_mem (mem_range_self i)]
  have hpiv : w i ∈ p.termSupport x y := by
    rw [p.mem_termSupport_iff x y hx,hxB,hyD]
    exact ⟨⟨0,rfl⟩,(hs _).mp hb,(hs _).mp hd⟩
  exact ⟨x,y,hx,hy,by rw [termSupport_eq_inter hs hx hpiv,hxB,hyD,he,he']⟩

end PluckerCoordinates
end Applications.Matroid
