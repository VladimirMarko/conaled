import Examples.SmoothMixedCodes
import Examples.NonCubicalClassification

/-! Manual replay of a user rule with an explicit requested result. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Replay
open CategoryTheory SquareKit
universe u v

abbrev Rule {X : Sort u} (Goal : X → Sort v) := (x : X) → Goal x

def request {X : Sort u} {Goal : X → Sort v} (x : X) (rule : Rule Goal) : Goal x := rule x

namespace Tree
open Cubical Cubical.SmoothModes IndexedTree Mixed RepresentableClassification
open Examples.SmoothIndexedTree Examples.SmoothMixedCodes

abbrev op := (follow flags).onTrees (follow_lawful flags)
abbrev law := Composition.onTrees_lawful _ (follow_lawful flags)
abbrev Patch := Patching (Projection.ofMap family)

def Filled : Prop :=
  let D := ofComposition family law
  IsPullback (raise.{0,1}.map (totalIso family).inv ≫ presentation.functor.map (classify underlying D))
    (raise.map family) (universal underlying)
    (raise.map (presentation.counitIso.app flags).inv ≫ presentation.functor.map (filledSystem.code D)) ∧
    Composition.pull D.lawful (inverse_square family) = op

theorem filled : Filled := ⟨filled_pullback family law, recover_comp family law⟩

def Goal (r : Patch) : Prop :=
  let d := ofLocal family r law
  let top := raise.{0,1}.map (totalIso family).inv ≫ presentation.functor.map (classify forget d)
  let bottom := raise.{0,1}.map (presentation.counitIso.app flags).inv ≫
    presentation.functor.map (localSystem.code d)
  IsPullback top (raise.map family) (universal forget) bottom ∧
    Composition.pull d.lawful (inverse_square family) = op ∧
    d.patch.pull (inverse_square family) = r ∧
    ∀ {Γ Δ : Base.{0}} (σ : Γ ⟶ flat.obj flags) (τ : Δ ⟶ Γ),
      localSystem.code ((d.reindex σ).reindex τ) =
        raisedSub τ ≫ raisedSub σ ≫ localSystem.code d

theorem derive : Rule Goal := fun r =>
  ⟨local_pullback family r law, filled.2, recover_patch family r law,
    fun σ τ => localSystem.code_reindex_comp (ofLocal family r law) σ τ⟩

theorem selected : Goal (treePatching (𝟙 flags)) :=
  request (Goal := Goal) (treePatching (𝟙 flags)) derive

-- Editable expansion of the application, with the classification proof
-- replaced by explicit horizontal pasting.
theorem expanded (r : Patch) : Goal r :=
  ⟨((inverse_square family).map raise.{0,1}).paste_horiz
      (raised_pullback forget (ofLocal family r law)),
    recover_comp family law, recover_patch family r law,
    fun σ τ => localSystem.code_reindex_comp (ofLocal family r law) σ τ⟩

theorem empty (b : Bool) :
    atLabel (universal forget) (atLabel encode (X := zero) (I := one) ⟨emptyPatch b⟩) =
      atLabel treeCode (X := zero) (I := one) ⟨b⟩ :=
  congrArg (fun t : raise.{0,1}.obj (trees (𝟙 flags)) ⟶ presentation.functor.obj localSystem.{0}.codes =>
    atLabel t (X := zero) (I := one) ⟨emptyPatch b⟩) selected.1.w

-- The open argument here is exactly the patch for the displayed map.
theorem with_patch : (r : Patch) → Goal r := fun r => request (Goal := Goal) r expanded

-- A derivation still awaiting its patch cannot discharge even the filled
-- goal directly. The independent filled route needs only the given law.
example : Filled := by
  fail_if_success exact with_patch
  exact filled

theorem cannot_guess :
    ¬ ∃ f : StageFilling nerveProjection, ∀ g, f = constantNerve g := by
  rintro ⟨f, h⟩
  exact distinct_at_empty (congrArg (fun c : StageFilling nerveProjection => c.op zero)
    ((h _).symm.trans (h _)))

-- Both endpoints coincide as whole terms, but an interior arrow distinguishes the sections.
open Cubical.Presheaf Examples.SmoothPointFilling
open Examples.CartesianHigherSeparation (Two nontrivial nontrivial_ne_one)

def sectionFor (g : Two) := (GroupNerve.chosenFilling g base).fill
  (projection (interval base)) (Cofibration.bot base) (OpenBox.empty _ trivialTerm)

theorem same (a b : Term (GroupNerve.family Two base)) : a = b := by
  apply Term.ext
  intro x
  let o := base.elementsMk (.op ⟨0⟩) PUnit.unit
  let f : o ⟶ x := Functor.Elements.homMk (Quiver.Hom.op (Cube.ofRaw (a := x.obj.unop) (b := ⟨0⟩) Fin.elim0))
    (show (PUnit.unit : PUnit) = x.val from Subsingleton.elim _ _)
  have h : a.val o = b.val o := (Cartesian.GroupNerve.zero_subsingleton Two).elim _ _
  exact (a.property f).symm.trans ((congrArg ((GroupNerve.family Two base).map f) h).trans (b.property f))

theorem endpoints :
    (∀ b, Term.reindex (sectionFor 1) (endpointSub base b) =
          Term.reindex (sectionFor nontrivial) (endpointSub base b)) ∧
    sectionFor 1 ≠ sectionFor nontrivial := by
  constructor
  · intro b
    exact same _ _
  · intro h
    have he : readArrow (GroupNerve.chosenFilling 1 base) =
        readArrow (GroupNerve.chosenFilling nontrivial base) :=
      congrArg (fun a => (a.val (freshExtension (base.elementsMk (.op ⟨0⟩) PUnit.unit))).arrow
        (fun _ => false) (fun _ => true)) h
    exact nontrivial_ne_one ((read_chosen _).symm.trans (he.symm.trans (read_chosen _)))

#print derive
#print axioms selected
#print axioms empty
#print axioms cannot_guess
#print axioms endpoints
end Tree

namespace Restriction
open Examples.NonCubicalClassification RepresentableClassification

structure Goal (f : Family context) where
  recovery : PresheafFamily.system.decode PresheafFamily.universalDecode
    (PresheafFamily.system.code f) ≅ f
  substitution : PresheafFamily.system.code (double.mapElements ⋙ successor.mapElements ⋙ f) =
    raisedSub double ≫ raisedSub successor ≫ PresheafFamily.system.code f

def change : Rule Goal :=
  fun f => ⟨PresheafFamily.recovery f, PresheafFamily.system.code_reindex_comp f successor double⟩

def twice : Goal family := request (Goal := Goal) family change

example : decoded.map (restriction 2 2) ≫ twice.recovery.hom.app (point 2) =
    twice.recovery.hom.app (point 2) ≫ family.map (restriction 2 2) :=
  twice.recovery.hom.naturality (restriction 2 2)

example : PresheafFamily.system.code (double.mapElements ⋙ successor.mapElements ⋙ family) =
    raisedSub double ≫ raisedSub successor ≫ code := twice.substitution

example : ((double ≫ successor).app (Opposite.op (SingleObj.star ℕ))) (2 : ℕ) = 5 := rfl
example : family.map (restriction 2 2) (1 : Fin 3) = (2 : Fin 3) := rfl
end Restriction

-- A different author can ask for data, with a dependent proof of optimality.
namespace Capacity
def Goal (n : Nat) := { i : Fin (n+1) // ∀ j : Fin (n+1), j ≤ i }
def largest : Rule Goal := fun n => ⟨Fin.last n, Fin.le_last⟩
example : (request (Goal := Goal) 0 largest).val.val = 0 := rfl
example : (request (Goal := Goal) 7 largest).val.val = 7 := rfl
end Capacity
end Replay
