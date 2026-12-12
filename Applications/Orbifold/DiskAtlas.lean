import Applications.Orbifolds.QuarterTurn
import Applications.Orbifold.Kinetic.Differential
import Mathlib.RingTheory.Complex
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.InducedCategory
import SquareKit.FrameSections

/-! The two disk charts retain the C4 action and all comparison arrows.
Coordinates in the second chart have half the radius. -/
noncomputable section
namespace Orbifold.DiskAtlas
open CategoryTheory Orbifolds.QuarterTurn SquareKit.FrameSections DiskConnection
open scoped ComplexConjugate ContDiff

abbrev Frame := ℂ ≃ₗ[ℝ] ℂ
abbrev Symmetric := {B : LinearMap.BilinForm ℝ ℂ // ∀ u v, B u v = B v u}

def tensor : Pull Frame Symmetric where
  apply L B := ⟨B.val.comp L.toLinearMap L.toLinearMap, fun u v => B.property (L u) (L v)⟩
  one _ := Subtype.ext (LinearMap.BilinForm.ext fun _ _ => rfl)
  mul _ _ _ := Subtype.ext (LinearMap.BilinForm.ext fun _ _ => rfl)

def density : Pull Frame ℝ where
  apply L ρ := ρ * |LinearMap.det L.toLinearMap|
  one ρ := by change ρ * |LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ)| = ρ; simp
  mul L K ρ := by
    change ρ * |LinearMap.det (L.toLinearMap.comp K.toLinearMap)| = _
    rw [LinearMap.det_comp, abs_mul, mul_assoc]

/-- The ordinary chain rule supplies composition of the frame labels of
smooth chart germs when the derivatives are invertible. -/
theorem derivative_comp {f g : ℂ → ℂ} {x : ℂ} {L K : Frame}
    (hf : HasFDerivAt f L.toContinuousLinearEquiv.toContinuousLinearMap x)
    (hg : HasFDerivAt g K.toContinuousLinearEquiv.toContinuousLinearMap (f x)) :
    HasFDerivAt (g ∘ f) (K * L).toContinuousLinearEquiv.toContinuousLinearMap x :=
  hg.comp x hf

def scale (b : Bool) : ℝ := if b then 2 else 1

theorem scale_pos (b : Bool) : 0 < scale b := by cases b <;> norm_num [scale]

abbrev Model := ActionCategory C4 Disk

def forget (x : Bool × Disk) : Model := ActionCategory.objEquiv C4 Disk x.2

abbrev Chart := InducedCategory Model forget

def label (x : Chart) : Bool := (show Bool × Disk from x).1
def point (x : Chart) : Disk := (show Bool × Disk from x).2

def coordinate (x : Chart) : ℂ := (point x : ℂ) / scale (label x)

variable {x y z : Chart}

def ratio (f : x ⟶ y) : ℂ :=
  scale (label x) * (f.hom.hom.val : ℂ) / scale (label y)

theorem ratio_ne (f : x ⟶ y) : ratio f ≠ 0 :=
  div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (scale_pos _).ne')
    f.hom.hom.val.ne_zero) (Complex.ofReal_ne_zero.mpr (scale_pos _).ne')

def transition (f : x ⟶ y) : Frame where
  toFun u := ratio f * u
  invFun u := (ratio f)⁻¹ * u
  left_inv _ := inv_mul_cancel_left₀ (ratio_ne f) _
  right_inv _ := mul_inv_cancel_left₀ (ratio_ne f) _
  map_add' := mul_add _
  map_smul' r u := by simp [Complex.real_smul, mul_left_comm]

theorem rotation (f : x ⟶ y) : (f.hom.hom.val : ℂ) * (point x : ℂ) = point y :=
  by
    let g : C4 := f.hom.hom
    exact congrArg (fun p : Disk => (p : ℂ)) (show g • point x = point y from f.hom.map_val)

theorem transition_coordinate (f : x ⟶ y) : transition f (coordinate x) = coordinate y := by
  change ratio f * coordinate x = _
  rw [ratio, coordinate, coordinate, ← rotation f]
  have h := Complex.ofReal_ne_zero.mpr (scale_pos (label x)).ne'
  field_simp

theorem transition_smooth (f : x ⟶ y) : ContDiff ℝ ∞ (transition f) :=
  (transition f).toContinuousLinearEquiv.contDiff

theorem derivative_transition (f : x ⟶ y) :
    HasFDerivAt (transition f) (transition f).toContinuousLinearEquiv.toContinuousLinearMap
      (coordinate x) := (transition f).toContinuousLinearEquiv.hasFDerivAt

def derivative : Chart ⥤ SingleObj Frame where
  obj _ := SingleObj.star Frame
  map := transition
  map_id x := by
    apply LinearEquiv.ext
    intro u
    change (scale (label x) : ℂ) * 1 / scale (label x) * u = u
    rw [mul_one, div_self (Complex.ofReal_ne_zero.mpr (scale_pos _).ne'), one_mul]
  map_comp {x y z} f g := by
    apply LinearEquiv.ext
    intro u
    change ratio (f ≫ g) * u = ratio g * (ratio f * u)
    change (scale (label x) : ℂ) * ((g.hom.hom.val : ℂ) * (f.hom.hom.val : ℂ)) /
      scale (label z) * u = _
    unfold ratio
    have h := Complex.ofReal_ne_zero.mpr (scale_pos (label y)).ne'
    field_simp

def coefficient (x : Chart) : ℝ := scale (label x)^2 * (4 / gap (point x)^2)

def form (x : Chart) : Symmetric :=
  ⟨coefficient x • innerₗ ℂ, fun u v => congrArg (coefficient x * ·) (real_inner_comm v u)⟩

theorem form_apply (x : Chart) (u v : ℂ) :
    (form x).val u v = coefficient x * (conj u * v).re := by
  change coefficient x * (v * conj u).re = _
  rw [mul_comm v]

theorem det_transition (f : x ⟶ y) :
    |LinearMap.det (transition f).toLinearMap| = Complex.normSq (ratio f) := by
  change |LinearMap.det (Algebra.lmul ℝ ℂ (ratio f))| = _
  rw [← Algebra.norm_apply, Algebra.norm_complex_apply, abs_of_nonneg (Complex.normSq_nonneg _)]

theorem ratio_sq (f : x ⟶ y) : Complex.normSq (ratio f) =
    scale (label x)^2 / scale (label y)^2 := by
  let g : C4 := f.hom.hom
  have hg : ‖(g.val : ℂ)‖ = 1 := Complex.norm_eq_one_of_mem_rootsOfUnity g.property
  rw [ratio, Complex.normSq_eq_norm_sq, norm_div, norm_mul, hg, mul_one,
    Complex.norm_of_nonneg (scale_pos _).le, Complex.norm_of_nonneg (scale_pos _).le, div_pow]

theorem gap_change (f : x ⟶ y) : gap (point y) = gap (point x) := by
  let g : C4 := f.hom.hom
  have hg : ‖(g.val : ℂ)‖ = 1 := Complex.norm_eq_one_of_mem_rootsOfUnity g.property
  rw [gap, gap, ← rotation f, Complex.normSq_mul, Complex.normSq_eq_norm_sq, hg, one_pow, one_mul]

theorem density_overlap (f : x ⟶ y) :
    coefficient x = coefficient y * |LinearMap.det (transition f).toLinearMap| := by
  rw [det_transition, ratio_sq, coefficient, coefficient, gap_change f]
  have h := scale_pos (label y)
  field_simp

theorem metric_overlap (f : x ⟶ y) (u v : ℂ) :
    (form x).val u v = (form y).val (transition f u) (transition f v) := by
  rw [form_apply, form_apply, density_overlap f, det_transition]
  have h : conj (transition f u) * transition f v = ↑(Complex.normSq (ratio f)) * (conj u * v) := by
    change conj (ratio f * u) * (ratio f * v) = _
    rw [map_mul, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, ← Complex.conj_mul']
    ring
  rw [h, Complex.re_ofReal_mul, mul_assoc]

def chart (b : Bool) (z : Disk) : Chart := (b,z)

/-- The comparison retains exactly the original C4-labelled Hom types. -/
def comparison : Chart ⥤ Model := inducedFunctor forget

instance : comparison.IsEquivalence where
  faithful := (fullyFaithfulInducedFunctor forget).faithful
  full := (fullyFaithfulInducedFunctor forget).full
  essSurj := ⟨fun x => ⟨chart false x.back, ⟨Iso.refl _⟩⟩⟩

def refineChart (z : Disk) : chart true z ⟶ chart false z :=
  InducedCategory.homMk (𝟙 (forget (false,z)))

theorem refine_apply (z : Disk) (u : ℂ) : transition (refineChart z) u = 2*u := by
  change (scale true : ℂ) * 1 / scale false * u = _
  norm_num [scale]

/-- Smooth scalar in either real two-dimensional chart. -/
def localDensity (b : Bool) (u : ℂ) :=
  scale b ^ 2 * (4 / gap ((scale b : ℂ) * u)^2)

theorem localDensity_at (x : Chart) :
    localDensity (label x) (coordinate x) = coefficient x := by
  rw [localDensity, coordinate, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (scale_pos _).ne')]
  rfl

theorem smooth_density (b : Bool) :
    ContDiffOn ℝ ∞ (localDensity b) {u | ‖u‖ < 1 / scale b} := by
  have h : ContDiff ℝ ∞ (fun u : ℂ => gap ((scale b : ℂ) * u)) := by
    simp only [gap, Complex.normSq_eq_norm_sq]
    exact contDiff_const.sub ((contDiff_const.mul contDiff_id).norm_sq ℝ)
  refine contDiffOn_const.mul (contDiffOn_const.div (h.contDiffOn.pow 2) ?_)
  intro u hu
  change ‖u‖ < 1 / scale b at hu
  have hn : ‖(scale b : ℂ) * u‖ < 1 := by
    rw [norm_mul, Complex.norm_of_nonneg (scale_pos _).le, mul_comm]
    exact (lt_div_iff₀ (scale_pos b)).mp hu
  apply pow_ne_zero
  rw [gap, Complex.normSq_eq_norm_sq]
  exact (sub_pos.mpr (by nlinarith [norm_nonneg ((scale b : ℂ) * u)])).ne'

theorem smooth_metric (b : Bool) (u v : ℂ) :
    ContDiffOn ℝ ∞ (fun z => localDensity b z * (conj u * v).re) {z | ‖z‖ < 1 / scale b} :=
  (smooth_density b).mul contDiffOn_const

theorem chart_domain (x : Chart) : ‖coordinate x‖ < 1 / scale (label x) := by
  rw [coordinate, norm_div, Complex.norm_of_nonneg (scale_pos _).le]
  apply (div_lt_div_iff_of_pos_right (scale_pos _)).mpr
  have h : dist (point x : ℂ) 0 < 1 := (point x).property
  rwa [dist_zero_right] at h

theorem change_smooth_inverse (f : x ⟶ y) : ContDiff ℝ ∞ (transition f).symm :=
  (transition f).symm.toContinuousLinearEquiv.contDiff

/-- Both the metric and area density use the same positive conformal
coefficient in real dimension two. -/
theorem coefficient_pos (x : Chart) : 0 < coefficient x := by
  have h : dist (point x : ℂ) 0 < 1 := (point x).property
  rw [dist_zero_right] at h
  have hg : 0 < gap (point x) := by
    rw [gap, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (point x : ℂ)]
  have hs := scale_pos (label x)
  unfold coefficient
  positivity

theorem area (x : Chart) :
    Real.sqrt ((form x).val 1 1 * (form x).val Complex.I Complex.I -
      (form x).val 1 Complex.I * (form x).val Complex.I 1) = coefficient x := by
  simp [form_apply, ← pow_two, Real.sqrt_sq (coefficient_pos x).le]

end Orbifold.DiskAtlas
