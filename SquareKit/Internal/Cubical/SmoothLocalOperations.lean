import SquareKit.Internal.Cubical.SmoothLocalLifting
import SquareKit.Internal.Cubical.SmoothSumComposition

/-! Operations on local displays before choosing coordinates for their codes. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree
universe u v
variable {M A B W D : Ordinary.{u}}

structure LocalOperations (p : M ⟶ W) where
  comp : Composition p
  lawful : comp.Lawful
  patch : Patching (Projection.ofMap p)

namespace LocalOperations
variable {p : M ⟶ W} {q : A ⟶ M} {f : A ⟶ W} {g : B ⟶ M} {r : B ⟶ A}
    (P : LocalOperations p)

def pull (e : IsPullback g r p f) : LocalOperations r where
  comp := Composition.pull P.lawful e
  lawful := Composition.pull_lawful P.lawful e
  patch := P.patch.pull e

def sum (Q : LocalOperations q) : LocalOperations (q ≫ p) where
  comp := Composition.total Q.comp P.lawful
  lawful := Composition.total_lawful Q.lawful P.lawful
  patch := P.patch.total Q.patch Q.lawful

def product {t : D ⟶ B} (i : D ⟶ W) {F : Composition t} (hF : F.Lawful) :
    LocalOperations (SectionSpace.display t i p) where
  comp := SectionSpace.compose i hF P.lawful
  lawful := SectionSpace.compose_lawful i hF P.lawful
  patch := SectionSpace.patching P.patch t i

def paths {a : Bool → (A ⟶ M)} (e : Vertical.Along p f a) : LocalOperations e.display where
  comp := _
  lawful := e.lawful P.lawful
  patch := e.patch P.patch P.lawful
end LocalOperations
end SquareKit.Cubical.SmoothModes
