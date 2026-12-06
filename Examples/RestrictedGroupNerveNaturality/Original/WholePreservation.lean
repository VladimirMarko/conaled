import Examples.RestrictedGroupNerveNaturality.Original.EquivalenceEvaluation
import Examples.RestrictedGroupNerveNaturality.Original.FieldReconstruction
import Examples.RestrictedGroupNerveNaturality.Original.PreservationRecords

section WholeRecordEvaluation
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryWholeRecord
open CategoryTheory EquivalenceFamilies
universe u v
section Generic
variable {C : Type u} [Category.{v} C] {A B C₀ D E F : C}
  (i : A ⟶ B) (f : B ⟶ C₀) (j : C₀ ⟶ D) (g : D ⟶ E) (h : C₀ ⟶ F) (k : F ⟶ E)
theorem compose_square (H : h ≫ k = j ≫ g) : (i ≫ f ≫ j) ≫ g = (i ≫ f ≫ h) ≫ k := by
  simpa only [Category.assoc] using congrArg (fun m => i ≫ f ≫ m) H.symm
end Generic
variable {Γ : Context.{u}} {A B C : Family Γ}
  (e d : Σ f : A ⟶ B, HomotopyEquivalence f) (g : B ⟶ C)
noncomputable def applyWhole
    (H : Term (homogeneousPath (equiv A B) (equivSections A B e) (equivSections A B d)))
    (x : Term A) := homogeneousPathMap g (RecoveryEquivalencePathEvaluation.applyAt e d H x)
end SquareKit.Cubical.Presheaf.RecoveryWholeRecord

end WholeRecordEvaluation

section ActualWholeEvaluation
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryActualWhole
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryActualPreservation
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ) (s : Term (liftedDecode a))
noncomputable def newReconstruction := Functor.whiskerLeft (newFields a σ).mapElements
  (fieldsToWhole (sourceObject .carrier (σ ≫ a) (s.reindex σ)) (targetObject .carrier (σ ≫ a))
    (uaPath .carrier (σ ≫ a) (s.reindex σ)))
noncomputable def oldWholeMap := (preservationIso a σ s).inv ≫
  Functor.whiskerLeft (oldFields a σ).mapElements (preservationToWhole .carrier a s) ≫ (wholeIso a σ s).hom
noncomputable def newWholeMap := Functor.whiskerLeft (newFields a σ).mapElements
  (preservationToWhole .carrier (σ ≫ a) (s.reindex σ))
theorem old_whole_map : (oldPreservationRecord a s σ).1 ≫ newReconstruction a σ s = oldWholeMap a σ s := by
  exact RecoveryWholeRecord.compose_square (preservationIso a σ s).inv
    (Functor.whiskerLeft (oldFields a σ).mapElements (preservationFieldsEquivalence .carrier a s).1)
    (uaFieldsIso a σ s).hom (newReconstruction a σ s)
    (Functor.whiskerLeft (oldFields a σ).mapElements
      (fieldsToWhole (sourceObject .carrier a s) (targetObject .carrier a) (uaPath .carrier a s)))
    (wholeIso a σ s).hom (reconstruction_square a σ s)
theorem new_whole_map : (newPreservationRecord a s σ).1 ≫ newReconstruction a σ s = newWholeMap a σ s := rfl
end SquareKit.Cubical.Presheaf.RecoveryActualWhole

end ActualWholeEvaluation

section WholeRecordRetag
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryWholeRecord
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ : Context.{u}} {A B C : Family Γ}
  (e d : Σ f : A ⟶ B, HomotopyEquivalence f) (g : B ⟶ C)
  (f₀ f₁ : A ⟶ C) (h₀ : e.1 ≫ g = f₀) (h₁ : d.1 ≫ g = f₁)
noncomputable def fromRecords
    (H : Term (homogeneousPath (equiv A B) (equivSections A B e) (equivSections A B d)))
    (x : Term A) : Term (homogeneousPath C (Term.map f₀ x) (Term.map f₁ x)) := by
  let h := applyWhole e d g H x
  exact pathLam (pathApp h)
    ((pathApp_zero h).trans (congrArg (fun m => Term.map m x) h₀))
    ((pathApp_one h).trans (congrArg (fun m => Term.map m x) h₁))
end SquareKit.Cubical.Presheaf.RecoveryWholeRecord

end WholeRecordRetag

section ActualWholeComparison
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryActualWhole
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryActualPreservation
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ) (s : Term (liftedDecode a))
noncomputable def fromRecords := RecoveryWholeRecord.fromRecords
  (oldPreservationRecord a s σ) (newPreservationRecord a s σ) (newReconstruction a σ s)
  (oldWholeMap a σ s) (newWholeMap a σ s) (old_whole_map a σ s) (new_whole_map a σ s)
noncomputable def fromSeed
    (H : Term (homogeneousPath (reindex (mapMotive (σ ≫ a) (s.reindex σ))
      (pair (𝟙 Δ) (carrierPoint (σ ≫ a)))) (mappedSeed a s σ) (seed (σ ≫ a) (s.reindex σ)))) :=
  fromRecords a σ s (seedContract a s σ H)
end SquareKit.Cubical.Presheaf.RecoveryActualWhole

end ActualWholeComparison
