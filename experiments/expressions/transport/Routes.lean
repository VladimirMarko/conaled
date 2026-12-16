import Lift
import Examples.ConstantSheafStreams

/-! Test the same power comparison in two targets. -/

noncomputable section
namespace StreamTransport
open CategoryTheory CategoryTheory.Limits Opposite
open SquareKit.ProductStreams SquareKit.LocallyConstantSheaf
open Examples.ConstantSheafStreams

set_option autoImplicit false
set_option warningAsError true

/-- A pair of independent inputs represented by two choices of a Boolean. -/
abbrev readers : Type ⥤ Type := coyoneda.obj (op Bool)

theorem paired (I : Type) : IsIso (comparePower readers Bool I) :=
  preserved _ _ _

theorem cantorian (I : Type) :
    comparePower (delta space) Bool I = canonicalComparison space I Bool :=
  (canonical_eq_piComparison _ _ _).symm

theorem finite (n : Nat) : IsIso (comparePower (delta space) Bool (Fin n)) := by
  rw [cantorian]
  exact canonicalComparison_isIso_of_finite space (Fin n) Bool

theorem obstruction : ¬ IsIso (comparePower (delta space) Bool Nat) := by
  rw [cantorian]
  exact canonical_not_iso

theorem identified :
    (StreamTransport.comparison (delta space) Bool).f = coalgebraComparison.f :=
  cantorian Nat

theorem finite_agreement (n : Nat) (m : Nat) (h : m ≤ n) (x : whole) (i : Fin m) :
    prefixSection n x (Fin.castLE h i) = prefixSection m x i := by
  rw [prefix_value, prefix_value]
  rfl

def last (n : Nat) (x : whole) := prefixSection (n+1) x (Fin.last n)

theorem demanded (n : Nat) (x : whole) : last n x = x.val n :=
  prefix_value _ _ _

theorem no_shared_lift :
    ¬ ∃ s : (obj space Cantor).obj.obj (op whole),
        (comparePower (delta space) Bool Nat).hom.app (op whole) s = categoricalCoordinates := by
  rw [cantorian]
  exact categoricalCoordinates_not_image

end StreamTransport
