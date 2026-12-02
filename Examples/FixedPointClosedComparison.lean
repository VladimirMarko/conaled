import SquareKit.ClosedComparison
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

/-! The canonical closed comparison for C₂ fixed points loses two distinct
endomorphisms of the regular action. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory MonoidalCategory Limits
namespace Examples.FixedPointClosedComparison
abbrev C2 := Multiplicative (ZMod 2)
abbrev Actions := SingleObj C2 ⥤ Type

/-- The regular two-element action. -/
def regular : Actions where
  obj _ := ZMod 2
  map g := ↾fun x => (show C2 from g).toAdd + x
  map_id _ := by ext x; exact zero_add x
  map_comp f g := by ext x; exact add_assoc (show C2 from g).toAdd (show C2 from f).toAdd x

/-- Fixed points use the actual categorical limit functor. -/
abbrev fixed : Actions ⥤ Type := lim

instance : fixed.IsRightAdjoint := ⟨_, ⟨constLimAdj⟩⟩
noncomputable instance : fixed.Braided := Functor.Braided.ofChosenFiniteProducts fixed

/-- The regular action has no fixed element. -/
theorem regular_fixed_empty (x : fixed.obj regular) : False := by
  let s := (Types.limitEquivSections regular) x
  have h := s.property (j := SingleObj.star C2) (j' := SingleObj.star C2) (show C2 from Multiplicative.ofAdd (1 : ZMod 2))
  change (1 : ZMod 2) + (show ZMod 2 from s.val (SingleObj.star C2)) = (show ZMod 2 from s.val (SingleObj.star C2)) at h
  have hz : (1 : ZMod 2) = 0 := add_right_cancel (h.trans (zero_add _).symm)
  exact one_ne_zero hz

/-- Equivariant identity as a fixed point of the actual internal Hom. -/
def identitySection : ((ihom regular).obj regular).sections :=
  ⟨fun _ => ↾fun x => x, by
    intro i j g
    change (↾fun x : ZMod 2 => (show C2 from g).toAdd + (-(show C2 from g).toAdd + x)) = (↾fun x => x)
    ext x
    exact add_neg_cancel_left _ _⟩

/-- Translation by one is another fixed point of the same internal Hom. -/
def translationSection : ((ihom regular).obj regular).sections :=
  ⟨fun _ => ↾fun x : ZMod 2 => x + 1, by
    intro i j g
    change (↾fun x : ZMod 2 => (show C2 from g).toAdd + ((-(show C2 from g).toAdd + x) + 1)) = (↾fun x => x + 1)
    ext x
    simp only [← add_assoc, add_neg_cancel, zero_add]⟩

noncomputable def identityPoint : fixed.obj ((ihom regular).obj regular) :=
  (Types.limitEquivSections _).symm identitySection
noncomputable def translationPoint : fixed.obj ((ihom regular).obj regular) :=
  (Types.limitEquivSections _).symm translationSection

theorem points_distinct : identityPoint ≠ translationPoint := by
  intro h
  have he := congrArg (fun x => ((Types.limitEquivSections ((ihom regular).obj regular) x).val (SingleObj.star C2)).hom (0 : ZMod 2)) h
  simp only [identityPoint, translationPoint, Equiv.apply_symm_apply] at he
  change (0 : ZMod 2) = 0 + 1 at he
  simp at he

/-- Both maps collide under Mathlib's canonical exponential comparison. -/
theorem canonical_collision :
    (expComparison fixed regular).app regular identityPoint =
      (expComparison fixed regular).app regular translationPoint := by
  apply ConcreteCategory.hom_ext
  intro x
  exact (regular_fixed_empty x).elim

/-- Strong monoidality does not make the canonical comparison invertible. -/
theorem canonical_not_iso : ¬ IsIso ((expComparison fixed regular).app regular) := by
  intro h
  have hinj := ((isIso_iff_bijective ((expComparison fixed regular).app regular)).mp h).injective
  exact points_distinct (hinj canonical_collision)

/-- The same failure belongs to the general right-tensor comparison used by H transport. -/
theorem right_closed_not_iso : ¬ IsIso
    (((ExceptionalInternalHom.TensorComparison.ofMonoidal fixed).closed regular).app regular) := by
  rw [ExceptionalInternalHom.TensorComparison.closed_eq_expComparison]
  exact canonical_not_iso
end Examples.FixedPointClosedComparison
