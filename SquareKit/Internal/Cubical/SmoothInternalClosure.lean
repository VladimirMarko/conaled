import SquareKit.Internal.Cubical.SmoothReflectedPath
import SquareKit.Internal.Cubical.SmoothLocalOperations
import SquareKit.Internal.Cubical.SmoothEquivalenceSpace

/-! Local operations and size bounds for the internal equivalence witness. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree
universe u v
variable {W M T A : Ordinary.{u}} {a : A ⟶ W} {t : T ⟶ W} {e : T ⟶ A} {p : M ⟶ W}

namespace ContractionSpace

def localOps (P : LocalOperations p) : LocalOperations (projection p) :=
  P.sum ((P.paths (family p)).product (𝟙 _) (P.pull (IsPullback.of_hasPullback p p).flip).lawful)

theorem small (hp : SmallFibers.{u, v} p) : SmallFibers.{u, v} (projection p) :=
  SmallFibers.comp (SectionSpace.small_fibers (𝟙 _) (hp.pull (IsPullback.of_hasPullback p p).flip)
    ((family p).small hp)) hp
end ContractionSpace

namespace DisplayedFiber
variable (h : e ≫ a = t)
def localOps (T' : LocalOperations t) (A' : LocalOperations a) : LocalOperations (target h) :=
  (T'.pull (IsPullback.of_hasPullback t a)).sum (A'.paths (family h))

theorem small (ht : SmallFibers.{u, v} t) (ha : SmallFibers.{u, v} a) :
    SmallFibers.{u, v} (target h) :=
  SmallFibers.comp ((family h).small ha) (ht.pull (IsPullback.of_hasPullback t a))

def proofOps {q : M ⟶ A} {F : Composition a} (hF : F.Lawful) (Q : LocalOperations q) :
    LocalOperations (isEquiv a q) :=
  (ContractionSpace.localOps Q).product (𝟙 _) hF

theorem proof_small {q : M ⟶ A} (ha : SmallFibers.{u, v} a) (hq : SmallFibers.{u, v} q) :
    SmallFibers.{u, v} (isEquiv a q) :=
  SectionSpace.small_fibers (𝟙 _) ha (ContractionSpace.small hq)
end DisplayedFiber
end SquareKit.Cubical.SmoothModes
