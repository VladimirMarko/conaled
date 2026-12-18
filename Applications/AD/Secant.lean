import Applications.AD.Core
import Applications.Incremental.Regular
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! A common first-order calculation for scaled finite edits and analytic tangents. -/
noncomputable section
namespace Applications.AD
open Incremental Filter Topology

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- At scale zero, updating forgets the entire direction. -/
abbrev scaled (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (t : ℝ) : ChangeObj :=
  ⟨E, E, fun x u => x + t • u⟩

theorem scaled_injective {t : ℝ} (ht : t ≠ 0) (x : E) :
    Function.Injective ((scaled E t).update x) := by
  intro u v h
  exact smul_right_injective E ht (add_left_cancel h)

namespace DMap

/-- The value at zero is certified independently by the analytic derivative. -/
def secant (f : DMap E F) (t : ℝ) : Incremental.Map (scaled E t) (scaled F t) where
  run := f.primal
  change x u := if t = 0 then f.derivative x u else
    t⁻¹ • (f.primal (x + t • u) - f.primal x)
  correct x u := by
    by_cases h : t = 0
    · simp [scaled, h]
    · simp [scaled, h, smul_inv_smul₀, add_sub_cancel]

theorem secant_limit (f : DMap E F) (x u : E) :
    Tendsto (fun t => (f.secant t).change x u) (𝓝[≠] (0 : ℝ)) (𝓝 (f.derivative x u)) := by
  apply ((f.correct x).hasLineDerivAt (v := u)).tendsto_slope_zero.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (ite_eq_right (show t ≠ 0 from ht)).symm

theorem secant_regular (f : DMap E F) (t : ℝ) : (f.secant t).Regular := by
  by_cases h : t = 0
  · subst t
    constructor <;> intros <;> simp [secant, scaled]
  · apply Incremental.Map.regular_of_injective _ _ _ _ _ (scaled_injective h)
    all_goals intros; simp [scaled, smul_add, add_assoc]

/-- At nonzero scale, uniqueness of the output edit forces the chain rule.
At zero, the chain rule is supplied by certified composition. -/
theorem secant_comp (g : DMap F G) (f : DMap E F) (t : ℝ) :
    (g.comp f).secant t = Incremental.comp (g.secant t) (f.secant t) := by
  refine Incremental.Map.ext (fun _ => rfl) ?_
  intro x u
  by_cases h : t = 0
  · simp [secant, h, comp, Incremental.comp]
  · apply scaled_injective h ((g.comp f).primal x)
    exact (((g.comp f).secant t).correct x u).trans
      ((Incremental.comp (g.secant t) (f.secant t)).correct x u).symm

/-- A finite update equation fixes the slope away from zero. Requiring its
limit fixes the missing tangent, without assuming linearity of the proposal. -/
theorem secant_unique (f : DMap E F) (d : ℝ → E → E → F)
    (update : ∀ t x u, f.primal x + t • d t x u = f.primal (x + t • u))
    (limit : ∀ x u, Tendsto (fun t => d t x u) (𝓝[≠] (0 : ℝ)) (𝓝 (d 0 x u)))
    (t : ℝ) (x u : E) : d t x u = (f.secant t).change x u := by
  have eq (s : ℝ) (hs : s ≠ 0) : d s x u = (f.secant s).change x u :=
    scaled_injective hs (f.primal x) ((update s x u).trans ((f.secant s).correct x u).symm)
  by_cases h : t = 0
  · subst t
    have hl := (limit x u).congr' (show (fun s => d s x u) =ᶠ[𝓝[≠] (0 : ℝ)]
        fun s => (f.secant s).change x u by
      filter_upwards [self_mem_nhdsWithin] with s hs using eq s hs)
    simpa [secant] using tendsto_nhds_unique hl (f.secant_limit x u)
  · exact eq t h

theorem secant_linear (L : E →L[ℝ] F) (t : ℝ) (x u : E) :
    ((linear L).secant t).change x u = L u := by
  by_cases h : t = 0
  · simp [secant, h, linear]
  · simp [secant, scaled, linear, h]

theorem secant_add (f g : DMap E F) (t : ℝ) (x u : E) :
    ((add f g).secant t).change x u = (f.secant t).change x u + (g.secant t).change x u := by
  by_cases h : t = 0
  · simp [secant, h, add]
  · simp [secant, scaled, h, add, smul_sub, smul_add]
    abel

theorem secant_scale (s : ℝ) (f : DMap E F) (t : ℝ) (x u : E) :
    ((scale s f).secant t).change x u = s • (f.secant t).change x u := by
  by_cases h : t = 0
  · simp [secant, h, scale]
  · simp [secant, h, scale, ← smul_sub, smul_comm t⁻¹ s]

theorem secant_pair (f : DMap E F) (g : DMap E G) (t : ℝ) :
    (pair f g).secant t = Incremental.pair (f.secant t) (g.secant t) := by
  refine Incremental.Map.ext (fun _ => rfl) ?_
  intro x u
  by_cases h : t = 0 <;> simp [pair, secant, Incremental.pair, h]

theorem secant_mul (f g : DMap E ℝ) (t : ℝ) (x u : E) :
    ((mul f g).secant t).change x u =
      f.primal x * (g.secant t).change x u + g.primal x * (f.secant t).change x u +
        t * (f.secant t).change x u * (g.secant t).change x u := by
  by_cases h : t = 0
  · simp [secant, mul, h]
  · apply scaled_injective h ((mul f g).primal x)
    refine (((mul f g).secant t).correct x u).trans ?_
    change f.primal (x + t • u) * g.primal (x + t • u) = _
    have hf : f.primal x + t • (f.secant t).change x u = f.primal (x + t • u) := (f.secant t).correct x u
    have hg : g.primal x + t • (g.secant t).change x u = g.primal (x + t • u) := (g.secant t).correct x u
    rw [← hf, ← hg]
    simp only [scaled, mul, smul_eq_mul]
    ring

end DMap
end Applications.AD
