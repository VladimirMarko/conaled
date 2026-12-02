import Applications.AlgebraicGeometry.ProjectiveLineAlgebra
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Sites.BigZariski

/-! Ordinary projective lines from two affine charts and Laurent inversion. -/
noncomputable section
namespace OrdinaryProjectiveLine
open CategoryTheory Limits AlgebraicGeometry Opposite
open scoped LaurentPolynomial
universe u
variable (R : Type u) [CommRing R]

abbrev base : Scheme.{u} := Spec (.of R)
abbrev affineLine : Scheme.{u} := Spec (.of (Polynomial R))
abbrev torus : Scheme.{u} := Spec (.of R[T;T⁻¹])

def inversion : torus R ≅ torus R :=
  Scheme.Spec.mapIso (LaurentPolynomial.invert (R := R)).toRingEquiv.toCommRingCatIso.op

@[simp] theorem inversion_hom : (inversion R).hom =
    Spec.map (CommRingCat.ofHom (LaurentPolynomial.invert (R := R)).toRingHom) := by
  change Spec.map (CommRingCat.ofHom (LaurentPolynomial.invert (R := R)).symm.toRingHom) = _
  rw [LaurentPolynomial.invert_symm]

@[simp] theorem inversion_inv : (inversion R).inv = (inversion R).hom := rfl
@[simp, reassoc] theorem inversion_square : (inversion R).hom ≫ (inversion R).hom = 𝟙 _ :=
  (inversion R).hom_inv_id

def overlap₀ : torus R ⟶ affineLine R := Spec.map (CommRingCat.ofHom Polynomial.toLaurent)
instance : IsOpenImmersion (overlap₀ R) :=
  IsOpenImmersion.of_isLocalization (Polynomial.X : Polynomial R)
def overlapInf : torus R ⟶ affineLine R := (inversion R).hom ≫ overlap₀ R
instance : IsOpenImmersion (overlapInf R) := by dsimp [overlapInf]; infer_instance

abbrev projectiveLine : Scheme.{u} := pushout (overlap₀ R) (overlapInf R)
abbrev chart₀ : affineLine R ⟶ projectiveLine R := pushout.inl _ _
abbrev chartInf : affineLine R ⟶ projectiveLine R := pushout.inr _ _
instance : IsOpenImmersion (chart₀ R) := inferInstanceAs (IsOpenImmersion (pushout.inl _ _))
instance : IsOpenImmersion (chartInf R) := inferInstanceAs (IsOpenImmersion (pushout.inr _ _))

@[reassoc] theorem overlap_condition : overlap₀ R ≫ chart₀ R = overlapInf R ≫ chartInf R :=
  pushout.condition

@[reassoc] theorem overlap_swapped : overlap₀ R ≫ chartInf R = overlapInf R ≫ chart₀ R := by
  apply (cancel_epi (inversion R).hom).mp
  simpa only [overlapInf, ← Category.assoc, inversion_square, Category.id_comp] using
    (overlap_condition R).symm

/-- Independently constructed global coordinate swap, using the scheme pushout. -/
def swap : projectiveLine R ⟶ projectiveLine R :=
  pushout.desc (chartInf R) (chart₀ R) (overlap_swapped R)

@[simp, reassoc] theorem chart₀_swap : chart₀ R ≫ swap R = chartInf R := pushout.inl_desc ..
@[simp, reassoc] theorem chartInf_swap : chartInf R ≫ swap R = chart₀ R := pushout.inr_desc ..
@[simp, reassoc] theorem swap_square : swap R ≫ swap R = 𝟙 _ := by
  apply pushout.hom_ext <;> simp [swap]

def swapIso : projectiveLine R ≅ projectiveLine R where
  hom := swap R
  inv := swap R
  hom_inv_id := swap_square R
  inv_hom_id := swap_square R

/-- Affine chart structure map to the chosen base. -/
def affineToBase : affineLine R ⟶ base R := Spec.map (CommRingCat.ofHom Polynomial.C)

theorem overlap_base : overlap₀ R ≫ affineToBase R = overlapInf R ≫ affineToBase R := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _ ≫ Spec.map _
  simp only [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change Polynomial.toLaurent (Polynomial.C r) =
    LaurentPolynomial.invert (Polynomial.toLaurent (Polynomial.C r))
  simp

def toBase : projectiveLine R ⟶ base R :=
  pushout.desc (affineToBase R) (affineToBase R) (overlap_base R)
@[simp, reassoc] theorem chart₀_toBase : chart₀ R ≫ toBase R = affineToBase R := pushout.inl_desc ..
@[simp, reassoc] theorem chartInf_toBase : chartInf R ≫ toBase R = affineToBase R := pushout.inr_desc ..
@[simp, reassoc] theorem swap_toBase : swap R ≫ toBase R = toBase R := by
  apply pushout.hom_ext <;> simp [swap, toBase]

abbrev overBase : Over (base R) := Over.mk (toBase R)
def swapOver : overBase R ⟶ overBase R := Over.homMk (swap R) (swap_toBase R)

def zeroAffine : base R ⟶ affineLine R := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))
def zero : base R ⟶ projectiveLine R := zeroAffine R ≫ chart₀ R
def infinity : base R ⟶ projectiveLine R := zeroAffine R ≫ chartInf R
@[simp, reassoc] theorem zero_swap : zero R ≫ swap R = infinity R := by simp [zero, infinity]
@[simp, reassoc] theorem infinity_swap : infinity R ≫ swap R = zero R := by simp [zero, infinity]
@[simp, reassoc] theorem zeroAffine_toBase : zeroAffine R ≫ affineToBase R = 𝟙 _ := by
  rw [zeroAffine, affineToBase, ← Spec.map_comp]
  rw [Spec.map_eq_id]
  ext r
  simp
@[simp, reassoc] theorem zero_toBase : zero R ≫ toBase R = 𝟙 _ := by simp [zero]
@[simp, reassoc] theorem infinity_toBase : infinity R ≫ toBase R = 𝟙 _ := by simp [infinity]

/-- Equality between points in the two charts is exactly Laurent overlap. -/
theorem chart_eq_iff (x y : affineLine R) : chart₀ R x = chartInf R y ↔
    ∃ z : torus R, overlap₀ R z = x ∧ overlapInf R z = y := by
  rw [show chart₀ R = colimit.ι (span (overlap₀ R) (overlapInf R)) WalkingSpan.left from rfl,
    show chartInf R = colimit.ι (span (overlap₀ R) (overlapInf R)) WalkingSpan.right from rfl,
    Scheme.IsLocallyDirected.ι_eq_ι_iff]
  constructor
  · rintro ⟨k, f, g, z, hf, hg⟩
    cases k with
    | none => cases f; cases g; exact ⟨z, hf, hg⟩
    | some k => cases k <;> cases f <;> cases g
  · rintro ⟨z, hx, hy⟩
    exact ⟨WalkingSpan.zero, WalkingSpan.Hom.fst, WalkingSpan.Hom.snd, z, hx, hy⟩

/-- The overlap is the actual intersection, with the given projection maps. -/
theorem overlap_isPullback : IsPullback (overlap₀ R) (overlapInf R) (chart₀ R) (chartInf R) := by
  apply IsOpenImmersion.isPullback (overlap₀ R) (overlapInf R) (chart₀ R) (chartInf R)
    (overlap_condition R).symm
  ext y
  change (∃ x, chart₀ R x = chartInf R y) ↔ ∃ z, overlapInf R z = y
  constructor
  · rintro ⟨x, h⟩
    obtain ⟨z, _, hz⟩ := (chart_eq_iff R x y).mp h
    exact ⟨z, hz⟩
  · rintro ⟨z, rfl⟩
    exact ⟨overlap₀ R z, (chart_eq_iff R _ _).mpr ⟨z, rfl, rfl⟩⟩

def overlapIso : torus R ≅ pullback (chart₀ R) (chartInf R) :=
  (overlap_isPullback R).isoPullback
@[simp, reassoc] theorem overlapIso_fst : (overlapIso R).hom ≫ pullback.fst _ _ = overlap₀ R :=
  (overlap_isPullback R).isoPullback_hom_fst
@[simp, reassoc] theorem overlapIso_snd : (overlapIso R).hom ≫ pullback.snd _ _ = overlapInf R :=
  (overlap_isPullback R).isoPullback_hom_snd

/-- The overlap member of the native span cover is redundant. -/
theorem charts_surjective (p : projectiveLine R) :
    (∃ x, chart₀ R x = p) ∨ (∃ x, chartInf R x = p) := by
  obtain ⟨k, x, hx⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective
    (span (overlap₀ R) (overlapInf R)) p
  cases k with
  | none =>
    left
    refine ⟨overlap₀ R x, ?_⟩
    rw [← Scheme.Hom.comp_apply]
    change ((span (overlap₀ R) (overlapInf R)).map WalkingSpan.Hom.fst ≫
      colimit.ι _ WalkingSpan.left) x = p
    rw [colimit.w]
    exact hx
  | some k => cases k with
    | left => exact Or.inl ⟨x, hx⟩
    | right => exact Or.inr ⟨x, hx⟩

def chart (i : Bool) : affineLine R ⟶ projectiveLine R :=
  if i then chartInf R else chart₀ R
instance (i : Bool) : IsOpenImmersion (chart R i) := by cases i <;> dsimp [chart] <;> infer_instance

/-- The genuine two-member affine open cover. -/
def chartCover : (projectiveLine R).OpenCover where
  I₀ := Bool
  X _ := affineLine R
  f := chart R
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, fun i => inferInstance⟩
    intro p
    rcases charts_surjective R p with ⟨x,h⟩ | ⟨x,h⟩
    · exact ⟨false, x, h⟩
    · exact ⟨true, x, h⟩
end OrdinaryProjectiveLine
