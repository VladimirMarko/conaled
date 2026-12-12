import Examples.SmoothTreeEvaluation
import SquareKit.Internal.Cubical.HomotopyLevels
import Examples.RestrictedGroupNerveComparison

/-! A nontrivial native loop survives the leaf inclusion at points. -/

set_option warningAsError true
noncomputable section
set_option autoImplicit false
namespace Examples.SmoothTreeSeparation
open CategoryTheory Opposite SquareKit.Cubical SmoothModes IndexedTree
open SmoothPointPatch (nerve)
open SmoothTreeEvaluation
open CartesianHigherSeparation (Two nontrivial)
open Presheaf HomotopyLevels
universe u

theorem reflect_square {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B) (g : B ⟶ A)
    (e : f ≫ g = 𝟙 A) (a b : Term A) (p q : Term (homogeneousPath A a b))
    (h : IsEmpty (Term (homogeneousPath _ p q))) :
    IsEmpty (Term (homogeneousPath _ (Term.map (pathMap f a b) p) (Term.map (pathMap f a b) q))) := by
  refine ⟨fun H => ?_⟩
  have K : Term (homogeneousPath _ (Term.map (pathMap (f ≫ g) a b) p)
      (Term.map (pathMap (f ≫ g) a b) q)) :=
    Term.map (pathMap (pathMap g (Term.map f a) (Term.map f b)) _ _) H
  rw [e] at K
  exact h.false K

abbrev V := Points.V (terminalSub nerve)

/-- Point restriction of the indexed tree object over the terminal projection. -/
def boxed : Family terminal.{0} := Functor.Elements.π terminal ⋙ V
def send : GroupNerve.family Two terminal ⟶ boxed where
  app x := (Points.j (terminalSub nerve)).app x.obj
  naturality _ _ f := (Points.j (terminalSub nerve)).naturality f.hom

def back (g : Two) : boxed ⟶ GroupNerve.family Two terminal where
  app x := (recoverNerve g).app x.obj
  naturality _ _ f := (recoverNerve g).naturality f.hom

theorem send_back (g : Two) : send ≫ back g = 𝟙 _ := by
  apply NatTrans.ext
  funext x
  exact congrArg (fun k => k.app x.obj) (nerve_recovery g)

open RestrictedGroupNerveComparison.Pointed
open CartesianHigherSeparation (nativeLoop no_native_two_path)
def toTerminal : CartesianHigherSeparation.point ⟶ Cartesian.restrict terminal where
  app _ := TypeCat.ofHom fun _ => PUnit.unit
  naturality _ _ _ := rfl

theorem loop_eq (g : Two) :
    Cartesian.homogeneousReindex (targetLoop Two terminal g) toTerminal = nativeLoop g := by
  apply Cartesian.Term.ext
  intro x
  apply Subtype.ext
  apply Cartesian.PiElement.ext
  intro y f r
  apply Cartesian.GroupSystem.ext
  funext v w
  change _ = _ * ((1 : Two)⁻¹ * 1) * _
  simp only [inv_one, mul_one]
  rfl

/-- Restrict the proposed two-path, then compare both loops over the representable point. -/
theorem source_separated :
    IsEmpty (Term (homogeneousPath _ (sourceLoop Two terminal 1) (sourceLoop Two terminal nontrivial))) := by
  refine ⟨fun H => ?_⟩
  let a := sourceUnit Two terminal
  let e := Cartesian.homogeneousIso _ a a ≪≫
    Cartesian.homogeneousIsoMap (GroupNerve.restrictionIso Two terminal)
      (Cartesian.restrictTerm a) (Cartesian.restrictTerm a)
  have K := Cartesian.homogeneousPathMap e.hom (Cartesian.homogeneousTerm H)
  have h (g : Two) : Cartesian.Term.map e.hom (Cartesian.restrictTerm (sourceLoop Two terminal g)) =
      targetLoop Two terminal g := raw_loop_comparison _ _ _
  rw [h, h] at K
  have T := Cartesian.homogeneousPathMap
    (Cartesian.pathReindexIso
      (Cartesian.intervalCoefficient (Cartesian.GroupNerve.family Two (Cartesian.restrict terminal)))
      (targetUnit Two terminal) (targetUnit Two terminal) toTerminal).hom
    (Cartesian.homogeneousReindex K toTerminal)
  change Cartesian.Term (Cartesian.homogeneousPath _
    (Cartesian.homogeneousReindex (targetLoop Two terminal 1) toTerminal)
    (Cartesian.homogeneousReindex (targetLoop Two terminal nontrivial) toTerminal)) at T
  rw [loop_eq, loop_eq] at T
  exact no_native_two_path.false T

def boxedLoop (g : Two) :=
  Term.map (pathMap send (sourceUnit Two terminal) (sourceUnit Two terminal)) (sourceLoop Two terminal g)

theorem boxed_separated :
    IsEmpty (Term (homogeneousPath _ (boxedLoop 1) (boxedLoop nontrivial))) :=
  reflect_square send (back 1) (send_back 1) _ _ _ _ source_separated

def boxedUnit := Term.map send (sourceUnit Two terminal)

theorem mapped_loop_one {B : Family terminal.{0}} (send : GroupNerve.family Two terminal ⟶ B) :
    Term.map (pathMap send (sourceUnit Two terminal) (sourceUnit Two terminal))
      (sourceLoop Two terminal 1) = homogeneousRefl (Term.map send (sourceUnit Two terminal)) := by
  apply Term.ext
  intro x
  apply Subtype.ext
  apply PiElement.ext
  intro y f r
  apply congrArg (send.app y)
  apply Cartesian.GroupSystem.ext
  funext v w
  change (if Cartesian.dmVertices r.down v 0 then (1 : Two) else 1)⁻¹ *
    (if Cartesian.dmVertices r.down w 0 then (1 : Two) else 1) = _
  simp only [ite_self]
  rfl

theorem boxedLoop_one : boxedLoop 1 = homogeneousRefl boxedUnit := mapped_loop_one send

/-- The included loop cannot be joined to reflexivity by a native path. -/
theorem boxed_nontrivial :
    IsEmpty (Term (homogeneousPath _ (homogeneousRefl boxedUnit) (boxedLoop nontrivial))) := by
  rw [← boxedLoop_one]
  exact boxed_separated

end Examples.SmoothTreeSeparation
