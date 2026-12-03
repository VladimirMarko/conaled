import Applications.Geometry.Nisnevich.Topology
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.Analysis.Complex.Basic
/-! Surjective étale maps need not be Nisnevich covers. These examples reject
residue splitting by a rational or real field-valued point. -/
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
namespace AlgebraicGeometry.Nisnevich.Separators
def imaginaryPair : StandardEtalePair ℚ where
  f := X ^ 2 + 1
  monic_f := by simpa using monic_X_pow_add_C (1 : ℚ) (by decide : 2 ≠ 0)
  g := derivative (X ^ 2 + 1)
  cond := ⟨1, 0, 1, by simp⟩
instance : Algebra.Etale ℚ imaginaryPair.Ring := inferInstance
lemma no_rational_root (x : ℚ) : ¬ imaginaryPair.HasMap x := by
  intro h
  have hx : x ^ 2 + 1 = 0 := by simpa [imaginaryPair] using h.1
  nlinarith [sq_nonneg x]
lemma complex_root : imaginaryPair.HasMap Complex.I := by
  constructor
  · simp [imaginaryPair]
  · simp [imaginaryPair, isUnit_iff_ne_zero]
instance : Nontrivial imaginaryPair.Ring := by
  have h : imaginaryPair.HasMap Complex.I := by
    constructor
    · simp [imaginaryPair]
    · simp [imaginaryPair, isUnit_iff_ne_zero]
  exact (imaginaryPair.lift Complex.I h).toRingHom.domain_nontrivial

def leg : Spec (.of imaginaryPair.Ring) ⟶ Spec (.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ imaginaryPair.Ring))
instance : Etale leg := by
  unfold leg
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  change (algebraMap ℚ imaginaryPair.Ring).Etale
  rw [RingHom.etale_algebraMap]
  infer_instance
instance : Surjective leg := inferInstance

lemma no_rational_section (a : Spec (.of ℚ) ⟶ Spec (.of imaginaryPair.Ring)) :
    a ≫ leg ≠ 𝟙 _ := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective a
  intro h
  have he : CommRingCat.ofHom (algebraMap ℚ imaginaryPair.Ring) ≫ φ =
      CommRingCat.ofHom (algebraMap ℚ ℚ) := by
    apply Spec.map_injective
    simpa [Spec.map_comp, leg, Spec.map_id] using h
  let ψ : imaginaryPair.Ring →ₐ[ℚ] ℚ :=
    { φ.hom with commutes' := fun r ↦ ConcreteCategory.congr_hom he r }
  exact no_rational_root (ψ imaginaryPair.X) (imaginaryPair.hasMap_X.map ψ)

lemma not_completelyDecomposed : ¬ AlgebraicGeometry.Nisnevich.CompletelyDecomposed
    (fun _ : Unit ↦ Spec (.of imaginaryPair.Ring)) (fun _ ↦ leg) := by
  rw [AlgebraicGeometry.Nisnevich.completelyDecomposed_iff_fieldLifting]
  intro h
  obtain ⟨i, a, ha⟩ := h ℚ (𝟙 _)
  exact no_rational_section a ha

lemma not_nisnevich : ¬ AlgebraicGeometry.Nisnevich.IsCover
    (fun _ : Unit ↦ Spec (.of imaginaryPair.Ring)) (fun _ ↦ leg) := by
  rw [AlgebraicGeometry.Nisnevich.IsCover, AlgebraicGeometry.Nisnevich.family_iff]
  exact fun h ↦ not_completelyDecomposed h.1

lemma no_complex_real_ringHom (φ : ℂ →+* ℝ) : False := by
  have h := congrArg φ Complex.I_sq
  simp only [map_pow, map_neg, map_one] at h
  nlinarith [sq_nonneg (φ Complex.I)]

def complexToReal : Spec (.of ℂ) ⟶ Spec (.of ℝ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))

lemma no_real_point (a : Spec (.of ℝ) ⟶ Spec (.of ℂ)) : False := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective a
  exact no_complex_real_ringHom φ.hom

lemma complex_not_completelyDecomposed :
    ¬ AlgebraicGeometry.Nisnevich.CompletelyDecomposed
      (fun _ : Unit ↦ Spec (.of ℂ)) (fun _ ↦ complexToReal) := by
  rw [AlgebraicGeometry.Nisnevich.completelyDecomposed_iff_fieldLifting]
  intro h
  obtain ⟨i, a, _⟩ := h ℝ (𝟙 _)
  exact no_real_point a

lemma etale_cover : Presieve.ofArrows (fun _ : Unit ↦ Spec (.of imaginaryPair.Ring))
    (fun _ ↦ leg) ∈ Scheme.etalePrecoverage (Spec (.of ℚ)) := by
  rw [Scheme.etalePrecoverage, Scheme.ofArrows_mem_precoverage_iff]
  refine ⟨?_, fun _ ↦ inferInstance⟩
  intro x
  obtain ⟨y, hy⟩ := leg.surjective x
  exact ⟨(), y, hy⟩
end AlgebraicGeometry.Nisnevich.Separators
