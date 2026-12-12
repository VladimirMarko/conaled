import Applications.Orbifold.DiskAtlas
import Examples.GeneralGroupoidAtlasInvariance
import Examples.SmoothNativeBibundleGlobal

/-! Metric, density and kinetic observations in the two presentations. -/
noncomputable section
namespace Examples.DiskDescent
open CategoryTheory Orbifold.DiskAtlas Orbifold.DiskConnection
open SquareKit SquareKit.FrameSections Orbifolds.QuarterTurn
open scoped ComplexConjugate

def metricSection := sectionOf derivative tensor form (fun f =>
  Subtype.ext (LinearMap.BilinForm.ext (metric_overlap f)))

def densitySection := sectionOf derivative density coefficient (fun f => density_overlap f)

theorem read_metric (x : Chart) : read derivative tensor metricSection x = form x :=
  read_section derivative tensor form (fun f => Subtype.ext (LinearMap.BilinForm.ext (metric_overlap f))) x

theorem read_density (x : Chart) : read derivative density densitySection x = coefficient x :=
  read_section derivative density coefficient (fun f => density_overlap f) x

def observed (x : Chart) (u v : ℂ) := (read derivative tensor metricSection x).val u v

theorem ordinary (z : Disk) (u v : ℂ) :
    observed (chart false z) u v = metric z u v := by
  rw [observed, read_metric, form_apply]
  change scale false ^ 2 * (4 / gap z ^ 2) * _ = _
  simp [scale, metric]

theorem kinetic (z : Disk) (v : ℂ) :
    observed (chart false z) v v / 2 = Orbifold.Kinetic.lagrangian z v := by
  rw [ordinary, Orbifold.Kinetic.lagrangian_metric]

theorem refined (z : Disk) (u v : ℂ) :
    observed (chart true z) u v = metric z (2*u) (2*v) := by
  rw [← ordinary, observed, observed, read_metric, read_metric, metric_overlap (refineChart z),
    refine_apply, refine_apply]

theorem refined_kinetic (z : Disk) (v : ℂ) :
    observed (chart true z) v v / 2 = Orbifold.Kinetic.lagrangian z (2*v) := by
  rw [refined, Orbifold.Kinetic.lagrangian_metric]

theorem half_density (u : ℂ) (hu : ‖u‖ < 1/2) :
    ∃ z : Disk, coordinate (chart true z) = u ∧
      read derivative density densitySection (chart true z) = 16/(1-4*‖u‖^2)^2 := by
  have h : 2*u ∈ disk := by
    change dist (2*u) 0 < 1
    rw [dist_zero_right, norm_mul, Complex.norm_ofNat]
    linarith
  refine ⟨⟨2*u,h⟩, ?_, ?_⟩
  · change 2*u / (scale true : ℂ) = _
    norm_num [scale]
  · rw [read_density, ← localDensity_at]
    change localDensity true (2*u / (scale true : ℂ)) = _
    norm_num [localDensity, scale, gap, Complex.normSq_eq_norm_sq, norm_mul]
    ring

/-- Coefficients at the same physical point cannot be invariant scalars. -/
theorem origin_density :
    read derivative density densitySection (chart false origin) = 4 ∧
      read derivative density densitySection (chart true origin) = 16 := by
  rw [read_density, read_density]
  change scale false ^ 2 * (4 / gap 0 ^ 2) = 4 ∧ scale true ^ 2 * (4 / gap 0 ^ 2) = 16
  norm_num [scale, gap]

def turn (b : Bool) : chart b origin ⟶ chart b origin :=
  InducedCategory.homMk (Functor.Elements.homMk quarterTurn
    (show quarterTurn • origin = origin by
      apply Subtype.ext
      rw [disk_smul_coe]
      change _ * (0 : ℂ) = 0
      rw [mul_zero]))

theorem isotropy (b : Bool) : turn b ≠ 𝟙 (chart b origin) := by
  intro h
  have he := congrArg (fun f : chart b origin ⟶ chart b origin => (f.hom.hom.val : ℂ)) h
  change Complex.I = 1 at he
  simpa using congrArg Complex.im he

/- The two Boolean indices here select coordinate scales. The completed
atlas uses them for distinct lifts. At the origin both comparisons can be
made on the full Hom types by reading the physical C4 label. -/
namespace AtOrigin
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open GeneralGroupoidCompletion.Disk
open SmoothNativeBibundleGlobal.Ineffective (loop loop_injective)

abbrev Completed (i j : Bool) :=
  (SheafGroupoid.Bundle.regularFunctor first).obj (GeneralGroupoidCompletion.Disk.origin i) ⟶
    (SheafGroupoid.Bundle.regularFunctor first).obj (GeneralGroupoidCompletion.Disk.origin j)

def completedLabels (i j : Bool) : Completed i j ≃ C4 :=
  (SheafGroupoid.Bundle.regularFullyFaithful first).homEquiv.symm.trans
    (originArrowEquiv i j)

def change (i j : Bool) (g : C4) :
    chart i Orbifolds.QuarterTurn.origin ⟶ chart j Orbifolds.QuarterTurn.origin :=
  InducedCategory.homMk (Functor.Elements.homMk g
    (show g • Orbifolds.QuarterTurn.origin = Orbifolds.QuarterTurn.origin by
      apply Subtype.ext
      rw [disk_smul_coe]
      change _ * (0 : ℂ) = 0
      rw [mul_zero]))

/-- Recover the derivative on every completed arrow between the two lifts.
The target scale is one, so each label acts after doubling. -/
theorem completed_derivative (a : Completed true false) (u : ℂ) :
    transition (change true false (completedLabels true false a)) u =
      (completedLabels true false a).val * (2*u) := by
  change ((scale true : ℂ) * (completedLabels true false a).val / scale false) * u = _
  norm_num [scale]
  ring

/-- Both section observations transport along each retained label. -/
theorem completed_overlap (a : Completed true false) (u v : ℂ) :
    let z := Orbifolds.QuarterTurn.origin
    let g : ℂ := (completedLabels true false a).val
    observed (chart true z) u v = metric z (g * (2*u)) (g * (2*v)) ∧
      read derivative density densitySection (chart true z) =
        read derivative density densitySection (chart false z) *
          |LinearMap.det (transition (change true false (completedLabels true false a))).toLinearMap| := by
  dsimp only
  constructor
  · rw [← completed_derivative a u, ← completed_derivative a v, ← ordinary,
      observed, observed, read_metric, read_metric]
    exact metric_overlap _ _ _
  · rw [read_density, read_density]
    exact density_overlap _

/-- Native BC4 records isotropy only. Its represented loops distinguish
exactly the same labels as the completed origin arrows. -/
theorem native_loops (i j : Bool) :
    Function.Injective (fun a => loop (completedLabels i j a)) :=
  loop_injective.comp (completedLabels i j).injective

end AtOrigin
end Examples.DiskDescent
