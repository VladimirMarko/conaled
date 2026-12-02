import Applications.Geometry.PointedMonoidCategory
import Applications.Geometry.PointedMonoidSpectrum
import Mathlib.Geometry.RingedSpace.PresheafedSpace.Gluing
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Nat.Units

/-! # Pointed geometric foundations in use

These applications check degenerate and nonzero cases, natural localization
comparison, and the native sheafed-space interfaces consumed by geometry.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open PointedMonoidAlgebra PointedMonoidSpectrum

namespace Examples.PointedMonoidGeometry

/-- Evaluation at zero remains a legitimate pointed map. -/
def killGenerator : Free →*₀ Free := (freeHomEquiv Free).symm 0

theorem killGenerator_value : killGenerator generator = 0 := by simp [killGenerator]

theorem generator_ne_zero : generator ≠ 0 := by
  exact WithZero.coe_ne_zero

/-- This map cannot be a zero-reflecting arrow of the unpointed comparison. -/
theorem killGenerator_not_zero_reflecting :
    ¬ ∀ a, killGenerator a = 0 → a = 0 := by
  intro h
  exact generator_ne_zero (h generator killGenerator_value)

/-- The pointed trivial object supplies the empty spectrum. -/
theorem trivial_spectrum_empty : IsEmpty (Prime PUnit) := inferInstance

/-- The initial pointed object supplies a nonempty spectrum. -/
theorem initial_spectrum_nonempty : Nonempty (Prime Initial) := ⟨closedPoint⟩

/-- A nonzero nilpotent denominator collapses localization. -/
theorem nilpotent_two_localization_trivial :
    Subsingleton (Localization (Submonoid.powers (2 : ZMod 4))) :=
  PointedMonoidLocalization.powers_subsingleton (n := 2) (by decide)

theorem nilpotent_two_ne_zero : (2 : ZMod 4) ≠ 0 := by decide

/-- The same nilpotent coordinate has empty principal open. -/
theorem nilpotent_two_open_empty : basicOpen (2 : ZMod 4) = ∅ :=
  basicOpen_eq_empty_of_nilpotent (n := 2) (by decide)

/-- The free coordinate is not a unit, detected by evaluation at the natural two. -/
theorem generator_not_isUnit : ¬ IsUnit generator := by
  intro h
  have ht : IsUnit (2 : ℕ) := by
    simpa using h.map ((freeHomEquiv ℕ).symm 2)
  exact (by decide : (2 : ℕ) ≠ 1) (Nat.isUnit_iff.mp ht)

/-- The torus chart is nonempty but omits the closed point of the affine line. -/
theorem generator_open_nonempty_proper :
    (basicOpen generator).Nonempty ∧ basicOpen generator ≠ Set.univ := by
  constructor
  · exact ⟨zeroPrime, generator_ne_zero⟩
  · intro h
    have hp : closedPoint (A := Free) ∈ basicOpen generator := h.symm ▸ Set.mem_univ _
    exact hp generator_not_isUnit

/-- The ring comparison maps an original coordinate to its localized image. -/
theorem localized_coordinate :
    PointedMonoidLocalization.ringEquiv (Submonoid.powers generator)
      (unit _ (PointedMonoidLocalization.of (Submonoid.powers generator) generator)) =
        algebraMap (Extension Free)
          (PointedMonoidLocalization.RingLocalization (Submonoid.powers generator))
            (unit Free generator) :=
  PointedMonoidLocalization.extensionToLocalization_unit_of _ _

/-- Evaluation at zero is compatible with localization when the target
also inverts zero, forcing its trivial object. -/
theorem killing_localized_coordinate :
    PointedMonoidLocalization.map (Submonoid.powers generator) (T := ⊤)
      killGenerator (fun _ _ => Submonoid.mem_top _)
      (PointedMonoidLocalization.of (Submonoid.powers generator) generator) =
        (0 : Localization (⊤ : Submonoid Free)) := by
  rw [PointedMonoidLocalization.map_of, killGenerator_value, map_zero]

universe u

/-- Native sheafed-space gluing uses the pointed category's actual limits. -/
theorem glued_cover (D : SheafedSpace.GlueData PointedCommMonCat.{u})
    (x : D.toGlueData.glued) :
    ∃ (i : D.J) (y : D.U i), (D.toGlueData.ι i).hom.base y = x :=
  D.ι_jointly_surjective x

/-- Native stalk extensionality uses the constructed limits, colimits and
forgetful filtered-colimit preservation, without caller-supplied instances. -/
theorem stalk_ext {X Y : SheafedSpace PointedCommMonCat.{u}} (f g : X ⟶ Y)
    (h : f.hom.base = g.hom.base)
    (h' : ∀ x, f.hom.stalkMap x =
      (Y.presheaf.stalkCongr (h ▸ rfl)).hom ≫ g.hom.stalkMap x) : f = g :=
  SheafedSpace.hom_stalk_ext f g h h'

end Examples.PointedMonoidGeometry
