import SquareKit.Internal.Cubical.SmoothFunctionGraph
import SquareKit.Internal.Cubical.SmoothInternalClosure
import SquareKit.Internal.Cubical.SmoothRelativeProof

/-! The internal sum of a function and its fiberwise contractibility witness. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.EquivalenceSpace
open CategoryTheory Limits IndexedTree FunctionGraph DisplayedFiber
universe u v
variable {W T A : Ordinary.{u}} (t : T ⟶ W) (a : A ⟶ W)

abbrev fibers := target (over t a)
def total : Ordinary.{u} := proofs (rangeMap t a) (fibers t a)
def forget : total t a ⟶ functions t a := isEquiv (rangeMap t a) (fibers t a)
def display : total t a ⟶ W := forget t a ≫ base t a

variable {t a}
def localOps (P : LocalOperations t) (Q : LocalOperations a) : LocalOperations (display t a) :=
  let X := P.pull (IsPullback.of_hasPullback (base t a) t).flip
  let Y := Q.pull (IsPullback.of_hasPullback (base t a) a).flip
  (Q.product t P.lawful).sum (proofOps Y.lawful (DisplayedFiber.localOps (over t a) X Y))

theorem small (ht : SmallFibers.{u, v} t) (ha : SmallFibers.{u, v} a) :
    SmallFibers.{u, v} (display t a) := by
  have x : SmallFibers.{u, v} (domain t a) := ht.pull (IsPullback.of_hasPullback (base t a) t).flip
  have y : SmallFibers.{u, v} (rangeMap t a) := ha.pull (IsPullback.of_hasPullback (base t a) a).flip
  intro X I w
  exact SmallFibers.comp (proof_small y (DisplayedFiber.small (over t a) x y))
    (SectionSpace.small_fibers t ht ha) w

variable {e : T ⟶ A} (v : VerticalInverse t a e) {F : Composition a} {G : Composition t}
    (hF : F.Lawful) (hG : G.Lawful)

include hF hG in
theorem introduce :
    ∃ (z : W ⟶ total t a) (i : W ⟶ functions t a) (w : i ≫ base t a = 𝟙 _)
      (h : z ≫ forget t a = i),
      z ≫ display t a = 𝟙 _ ∧ e ≫ sectionOf w a = sectionOf w t ≫ universal t a ∧
      let c := centerAt (square w a) (fibers t a) z h
      c ≫ source (over t a) = v.inv ≫ sectionOf w t ∧ c ≫ fibers t a = sectionOf w a ∧
        (family (over t a)).line c = v.right.post (sectionOf w a) := by
  obtain ⟨i, w, k⟩ := classify v.over
  obtain ⟨z, h, p⟩ := v.relative (square w t) (square w a) k hF hG (over t a)
  exact ⟨z, i, w, h, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ base t a) h).trans w), k, p⟩
end SquareKit.Cubical.SmoothModes.EquivalenceSpace
