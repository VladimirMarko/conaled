import Applications.Matroid.TractDuality
import Applications.Matroid.CocircuitVectors

/-! # Circuit signatures and the two factors of a Plücker relation -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.PluckerCoordinates
open Coefficients SignedComplement Set Function FieldPlucker
variable {F E : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  {r s : ℕ} (p : PluckerCoordinates F E r) (a : (Fin r ⊕ Fin s) ≃ E)

/-- Circuit vectors use the signed complement with identity involution. -/
def circuitVectors : Set (E → F) := (p.signedComplement a).cocircuitVectors

theorem circuitVectors_change (hp : p.Weak) (d : (Fin r ⊕ Fin s) ≃ E) :
    p.circuitVectors a = p.circuitVectors d := by
  let := Fintype.ofEquiv _ a
  exact (scalarEquivalent_iff_cocircuitVectors (hp.signedComplement a)
    (hp.signedComplement d)).mp ⟨_,p.signedComplement_change a d⟩

theorem circuitVectors_support [Finite E] (hp : p.Weak) (C : Set E) :
    C ∈ support '' p.circuitVectors a ↔ (p.native hp).IsCircuit C := by
  rw [circuitVectors,cocircuitVectors_support (hp.signedComplement a),
    native_signedComplement,_root_.Matroid.dual_isCocircuit_iff]

theorem circuitVectors_map {G : Type*} [CommGroupWithZero G] [NullRelation G] [Tract G]
    (g : Hom F G) (z : E → G) :
    z ∈ (p.map g).circuitVectors a ↔
      ∃ x ∈ p.circuitVectors a, ∃ u : Gˣ, z = fun f ↦ u.val * g (x f) := by
  rw [circuitVectors,signedComplement_map,cocircuitVectors_map]
  rfl

variable {p : PluckerCoordinates F E (r+1)} {b : E} {y : Fin r → E}

/-- Vary the leading label, leaving the tail fixed. -/
def tailVector (p : PluckerCoordinates F E (r+1)) (y : Fin r → E) (f : E) : F :=
  p (Fin.cons f y)

private theorem head_ratio (p : PluckerCoordinates F E (r+1)) (b f : E) (y : Fin r → E) :
    replacementChart p (Fin.cons b y) f 0 = p.tailVector y f / p.tailVector y b := by
  have he : update (Fin.cons b y : Fin (r+1) → E) 0 f = Fin.cons f y := by
    funext i
    cases i using Fin.cases <;> simp
  rw [replacementChart,he]
  rfl

theorem tailVector_mem (hb : p.tailVector y b ≠ 0) :
    p.tailVector y ∈ p.cocircuitVectors := by
  refine ⟨Fin.cons b y,hb,0,Units.mk0 _ hb,?_⟩
  funext f
  simp only [head_ratio,Units.val_mk0,mul_div_cancel₀ _ hb]

theorem tailVector_support [Finite E] (hp : p.Weak) (hb : p.tailVector y b ≠ 0) :
    support (p.tailVector y) = (p.native hp).fundCocircuit b (insert b (range y)) := by
  have he := replacementChart_support hp (show p (Fin.cons b y) ≠ 0 from hb) 0
  rw [Fin.range_cons,Fin.cons_zero] at he
  rw [← he]
  ext f
  simp [mem_support,head_ratio,hb]

theorem tailVector_zero (p : PluckerCoordinates F E (r+1)) {f : E} (hf : f ∈ range y) :
    p.tailVector y f = 0 := by
  by_contra hn
  exact (Fin.cons_injective_iff.mp (p.injective_of_ne_zero hn)).1 hf

variable (p : PluckerCoordinates F E (r+1)) (a : (Fin (r+1) ⊕ Fin (s+1)) ≃ E)
  (d : (Fin (r+2) ⊕ Fin s) ≃ E)

/-- The product of the two tail vectors agrees on all labels with
the original terms padded by zeros, up to one unit independent of position. -/
theorem tail_product (y : Fin r → E) :
    ∃ u : Fˣ, (fun f ↦ (p.signedComplement a).tailVector (d ∘ Sum.inr) f * p.tailVector y f) ∘ d =
      fun j ↦ u.val * Sum.elim (p.relationTerms (d ∘ Sum.inl) y) (fun _ : Fin s ↦ 0) j := by
  refine ⟨Units.mk0 (orientation a ((shift (r+1) s).symm.trans d) * Tract.epsilon)
    (mul_ne_zero (orientation_ne_zero _ _) Tract.epsilon_ne_zero),?_⟩
  funext j
  cases j with
  | inl i =>
    simp only [comp_apply,tailVector,insertion,Units.val_mk0,Sum.elim_inl,relationTerms,pow_succ]
    rw [show ∀ x y z t w : F, x * y * (z * y * t * w) = x * z * (y * y) * t * w from
      fun _ _ _ _ _ ↦ by ac_rfl,Tract.epsilon_mul_self,mul_one]
  | inr i =>
    rw [comp_apply,tailVector_zero (y := d ∘ Sum.inr) _ (f := d (Sum.inr i)) ⟨i,rfl⟩]
    simp

/-- At a contributing pivot this gives the two normalized factors.
The identity still holds at a zero denominator by total division. -/
theorem tail_product_ratio (y : Fin r → E) (i j : Fin (r+2)) :
    let x := (p.signedComplement a).tailVector (d ∘ Sum.inr)
    let z := p.tailVector y
    let v := d ∘ Sum.inl
    x (v i) / x (v j) * (z (v i) / z (v j)) = p.relationTerms v y i / p.relationTerms v y j := by
  obtain ⟨u,hu⟩ := p.tail_product a d y
  intro x z v
  have he (k) : x (v k) * z (v k) = u.val * p.relationTerms v y k := congrFun hu (Sum.inl k)
  rw [div_mul_div_comm,he,he,mul_div_mul_left _ _ u.ne_zero]

end Applications.Matroid.PluckerCoordinates
