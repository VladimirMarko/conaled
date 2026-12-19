import Applications.Orbifolds.Axes
import Applications.Orbifolds.CircleCharts

/-! Test the sum on first-order sections. -/
noncomputable section
namespace Examples.Axes
open CategoryTheory SquareKit SmoothPresentationSite SmoothGeometricKL SmoothOpenSite
open Orbifolds.Axes Orbifolds.FormalCircle
local notation "Sh" => Sheaf SmoothOpenSite.topology Type
local notation "line" => SmoothOpenSite.scalar
local notation "D" => PresentationGeometry.infinitesimal SmoothOpenSite.topology

abbrev T (F : Sh) := (SheafFunction.exponential D F).obj.obj (atStage pt)
abbrev read (F : Sh) := dualSectionsEquiv F pt

theorem distinct : (1 : Carrier pt) ≠ 0 := by
  intro h
  have e := congrArg real h
  rw [map_one,map_zero] at e
  exact one_ne_zero e

/-- Even an operation with no group laws and no required base for its output fails. -/
theorem obstruction :
    ¬ ∃ add : ∀ (p q : T wedge), origin (F := wedge) (read wedge p) =
        origin (F := wedge) (read wedge q) → T wedge,
      ∀ p q h (f : wedge ⟶ line),
        evaluate f (read wedge (add p q h)) =
          evaluate f (read wedge p) + evaluate f (read wedge q) := by
  rintro ⟨add,natural⟩
  obtain ⟨p,hp⟩ := (read wedge).surjective (horizontal 1)
  obtain ⟨q,hq⟩ := (read wedge).surjective (vertical 1)
  have h : origin (F := wedge) (read wedge p) = origin (F := wedge) (read wedge q) := by
    rw [hp,hq]; exact based _ _
  refine no_sum 1 1 distinct distinct ⟨read wedge (add p q h),fun f => ?_⟩
  simpa only [hp,hq] using natural p q h f

theorem unit_test :
    ¬ ∃ s : (unitDiagram wedge).Section (atStage disk),
      ∀ f : wedge ⟶ line, ∃ t : Arc line,
        Nonempty (asSection (F := line) (f.hom.app _ s.val) ≅ asSection (F := line) t) ∧
        (actual pt t).snd = evaluate f (horizontal 1) + evaluate f (vertical 1) :=
  no_iso_sum 1 1 distinct distinct

theorem outside : (ray 1,ray 1) ∉ axes.obj (atStage disk) := by
  have h : ray 1 ≠ 0 := by
    intro e
    have u := ray_speed 1
    rw [e,zero_speed] at u
    exact distinct u.symm
  exact fun e => ((branches _).mp e).elim h h

theorem equation : ray 1 * ray 1 = 0 := by
  apply (actual pt).injective
  have h : actual pt (ray 1) = (⟨0,1⟩ : DualNumber (Carrier pt)) :=
    (actual pt).apply_symm_apply _
  rw [(actual pt).map_mul,h,(actual pt).map_zero]
  apply TrivSqZeroExt.ext
  · change (0 : Carrier pt)*0 = 0; exact zero_mul _
  · change (0 : Carrier pt)*1 + 1*0 = 0; simp

end Examples.Axes
