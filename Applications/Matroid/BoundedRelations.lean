import Applications.Matroid.ThreeTermExchange

/-! # Grassmann–Plücker relations up to a set-difference bound -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.PluckerCoordinates
open Set Coefficients
variable {F E : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  {r m : ℕ} {p : PluckerCoordinates F E r}

/-- Bound the number of distinct long-tuple labels absent from the short
tuple. Retain all indices, signs and repeated labels in the relation. -/
def Bounded : {r : ℕ} → PluckerCoordinates F E r → ℕ → Prop
  | 0, _, _ => True
  | _+1, q, m => ∀ x y, (range x \ range y).ncard ≤ m → NullFamily (q.relationTerms x y)

theorem Strong.bounded (hp : p.Strong) (m : ℕ) : p.Bounded m := by
  cases r with
  | zero => trivial
  | succ => exact fun x y _ ↦ hp x y

theorem Bounded.mono {l : ℕ} (hp : p.Bounded m) (hle : l ≤ m) : p.Bounded l := by
  cases r with
  | zero => trivial
  | succ => exact fun x y h ↦ hp x y (h.trans hle)

theorem Bounded.threeTerm (hp : p.Bounded m) (hm : 3 ≤ m) : p.ThreeTerm := by
  cases r with
  | zero => trivial
  | succ => exact fun x y h ↦ hp x y (h.trans_le hm)

theorem bounded_rank_succ_iff (p : PluckerCoordinates F E r) :
    p.Bounded (r+1) ↔ p.Strong := by
  refine ⟨fun hp ↦ ?_,fun h ↦ h.bounded _⟩
  cases r with
  | zero => trivial
  | succ n =>
    intro x y
    apply hp
    apply (ncard_le_ncard sdiff_subset (finite_range x)).trans
    rw [← image_univ]
    exact (ncard_image_le).trans (by simp)

theorem Bounded.exchange (hp : p.Bounded m) {B D : Set E}
    (hb : p.IsBase B) (hd : p.IsBase D) (hlt : (D \ B).ncard < m)
    (x : E) (hx : x ∈ B \ D) : ∃ y ∈ D \ B, p.IsBase (insert y (B \ {x})) := by
  obtain ⟨v,rfl,hv⟩ := hb
  obtain ⟨w,rfl,hw⟩ := hd
  obtain ⟨⟨i,rfl⟩,hi⟩ := hx
  cases r with
  | zero => exact Fin.elim0 i
  | succ n =>
    apply p.exchange_of_null hv hw i hi
    apply hp
    rw [exchange_index_size (p.injective_of_ne_zero hv) i hi]
    exact hlt

theorem gap_decreases {B D : Set E} {x y : E} (hf : D.Finite)
    (hx : x ∈ B \ D) (hy : y ∈ D \ B) :
    (D \ insert y (B \ {x})).ncard < (D \ B).ncard := by
  have hsub : D \ insert y (B \ {x}) ⊂ D \ B := by
    have := hx.2
    refine ⟨?_,fun h ↦ (h hy).2 (mem_insert _ _)⟩
    intro z hz
    simp only [mem_sdiff,mem_insert_iff,mem_singleton_iff] at hz ⊢
    grind
  exact ncard_lt_ncard hsub hf.sdiff

/-- A short enough gap forces a path, even if the full support fails exchange. -/
theorem Bounded.basisPath (hp : p.Bounded m) {B D : Set E}
    (hb : p.IsBase B) (hd : p.IsBase D) (hlt : (D \ B).ncard < m) :
    BasisPath p.IsBase B D := by
  by_cases hs : B ⊆ D
  · rw [eq_of_subset_of_ncard_le hs (hd.ncard.trans_le hb.ncard.ge) hd.finite]
    exact .refl hd
  obtain ⟨x,hx⟩ := not_subset.mp hs
  obtain ⟨y,hy,hn⟩ := hp.exchange hb hd hlt x hx
  have hdec := gap_decreases hd.finite hx hy
  exact ((BasisPath.refl hb).step x y hx.1 hy.2 hn).trans
    (Bounded.basisPath hp hn hd (hdec.trans hlt))
termination_by (D \ B).ncard
decreasing_by exact hdec

end Applications.Matroid.PluckerCoordinates
