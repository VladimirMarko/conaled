import Applications.Matroid.SignaturePotential

/-! # Alternating coordinates from listed basis values -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Coefficients Equiv Set Function
variable {F E : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  {r : ℕ} {M : _root_.Matroid E} {A B : Set E} {x y : E}

namespace BasisListing
variable (L : BasisListing M r) (q : Set E → Fˣ)

open Classical in
private def value (b : Fin r → E) : F :=
  if h : M.IsBase (range b) ∧ Injective b then
    InitialTract.signMap (Perm.sign (L.reindex h.1 h.2 rfl).choose) * (q (range b)).val
  else 0

private theorem value_perm (ha : M.IsBase A) (σ : Perm (Fin r)) :
    L.value q (L.tuple A ∘ σ) = InitialTract.signMap (Perm.sign σ) * (q A).val := by
  have hr : range (L.tuple A ∘ σ) = A := by rw [σ.surjective.range_comp,L.image ha]
  have hi := (L.injective ha).comp σ.injective
  unfold value
  rw [dite_eq_left ⟨hr.symm ▸ ha,hi⟩]
  have he := (L.reindex (hr.symm ▸ ha) hi rfl).choose_spec
  congr 1
  · congr 2
    apply L.perm_eq (hr.symm ▸ ha)
    intro i
    exact (congrFun he i).trans (by simp [hr])
  · rw [hr]

private theorem value_ne_zero (b : Fin r → E) :
    L.value q b ≠ 0 ↔ M.IsBase (range b) ∧ Injective b := by
  unfold value
  split
  · rename_i h
    exact iff_of_true (mul_ne_zero (Group.isUnit _ |>.map InitialTract.signMap).ne_zero
      (q _).ne_zero) h
  · simp_all

/-- Extend arbitrary values on listed bases by alternation, setting
every tuple outside the support to zero. -/
def coordinates : PluckerCoordinates F E r where
  toFun := L.value q
  nonzero := by
    obtain ⟨A,hA⟩ := M.exists_isBase
    exact ⟨L.tuple A,(L.value_ne_zero q _).mpr ⟨by rwa [L.image hA],L.injective hA⟩⟩
  repeated b i j hij h := by
    by_contra hn
    exact hij (((L.value_ne_zero q b).mp hn).2 h)
  swap b i j hij := by
    classical
    by_cases hb : L.value q b ≠ 0
    · obtain ⟨ha,hi⟩ := (L.value_ne_zero q b).mp hb
      obtain ⟨σ,hσ⟩ := L.reindex ha hi rfl
      conv_lhs => rw [← hσ]
      change L.value q (L.tuple (range b) ∘ (σ * Equiv.swap i j : Perm (Fin r))) = _
      rw [L.value_perm q ha,Perm.sign_mul,Perm.sign_swap hij,map_mul,mul_comm _ (InitialTract.signMap _),
        show InitialTract.signMap (F := F) (-1) = Tract.epsilon from InitialTract.evaluateMonoid_epsilon,
        mul_assoc,← L.value_perm q ha σ,hσ]
    rw [not_ne_iff.mp hb, mul_zero]
    by_contra hn
    obtain ⟨ha,hi⟩ := (L.value_ne_zero q _).mp hn
    rw [(Equiv.swap i j).surjective.range_comp] at ha
    exact hb ((L.value_ne_zero q b).mpr ⟨ha,hi.of_comp_right (Equiv.swap i j).surjective⟩)

theorem coordinates_tuple (ha : M.IsBase A) :
    L.coordinates q (L.tuple A) = (q A).val := by
  simpa [coordinates] using L.value_perm q ha 1

theorem coordinates_isBase (A : Set E) : (L.coordinates q).IsBase A ↔ M.IsBase A := by
  constructor
  · rintro ⟨b,rfl,hb⟩
    exact ((L.value_ne_zero q b).mp hb).1
  · intro ha
    exact ⟨L.tuple A,L.image ha,by rw [coordinates_tuple L q ha]; exact (q A).ne_zero⟩

end BasisListing

variable {L : BasisListing M r} {q : Set E → Fˣ} {Y : Set (E → F)}

open Classical in
theorem IsPotential.replacement_ratio (h : IsPotential L Y q) {b : Fin r → E}
    (hb : L.coordinates q b ≠ 0) (i : Fin r) (e : Exchange M (range b) B (b i) y) :
    L.coordinates q (update b i y) / L.coordinates q b = ratio M Y (range b) (b i) y := by
  have hi := (L.coordinates q).injective_of_ne_zero hb
  obtain ⟨σ,hσ⟩ := L.reindex e.source hi rfl
  have hu : update b i y = L.tuple B ∘ (L.perm e * σ : Perm (Fin r)) := by
    funext j
    rw [comp_apply,Perm.mul_apply,L.perm_apply]
    change update b i y j = Equiv.swap (b i) y ((L.tuple (range b) ∘ σ) j)
    rw [hσ]
    by_cases hj : j = i
    · simp [hj]
    rw [update_of_ne hj,Equiv.swap_apply_of_ne_of_ne (hi.ne hj)
      (ne_of_mem_of_not_mem (mem_range_self j) e.fresh)]
  have hval := (L.coordinates q).apply_perm (L.tuple (range b)) σ
  rw [hσ,L.coordinates_tuple q e.source] at hval
  rw [div_eq_iff hb,hu,PluckerCoordinates.apply_perm,L.coordinates_tuple q e.target,
    Perm.sign_mul,map_mul,h e,hval,← BasisListing.sign]
  have hs' : L.sign F e * L.sign F e = 1 := by
    unfold BasisListing.sign
    rw [← map_mul,Int.units_mul_self,map_one]
  calc
    _ = (L.sign F e * L.sign F e) *
        (ratio M Y (range b) (b i) y * (InitialTract.signMap (Perm.sign σ) * (q (range b)).val)) := by ac_rfl
    _ = _ := by rw [hs',one_mul]

end Applications.Matroid
