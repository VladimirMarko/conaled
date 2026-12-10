import SquareKit.Internal.Cubical.StructureMapNaturality.Substitution

section PiMapEvaluation
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryPiMapEvaluation
open CategoryTheory EquivalenceFamilies StructureIdentity.Native
universe u
variable {Γ Δ : Context.{u}} (T : Family Γ) (R Q : Family (total T)) (σ : Δ ⟶ Γ)
theorem app_comparison (m : Term (pi T (maps R Q))) :
    app (Term.map (RecoveryPiMapsSubstitution.comparison T R Q σ).hom (m.reindex σ)) =
    Term.map (RecoveryMapFamilySubstitution.mapsIso (A := R) (B := Q) (liftSub T σ)).hom
      ((app m).reindex (liftSub T σ)) := rfl
theorem decode_app_comparison (m : Term (pi T (maps R Q))) :
    EquivalenceFamilies.decodeMap (app (Term.map (RecoveryPiMapsSubstitution.comparison T R Q σ).hom (m.reindex σ))) =
      Functor.whiskerLeft (liftSub T σ).mapElements (EquivalenceFamilies.decodeMap (app m)) := rfl
variable {Ξ : Context.{u+1}} {A B C D : Family Ξ}
theorem decode_conjugate (i : A ≅ C) (j : B ≅ D) (m : Term (maps A B)) :
    EquivalenceFamilies.decodeMap (Term.map (functionCongr i j).hom m) = i.inv ≫ EquivalenceFamilies.decodeMap m ≫ j.hom := rfl
end SquareKit.Cubical.Presheaf.RecoveryPiMapEvaluation

end PiMapEvaluation

section PiMapConjugation
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryPiMapEvaluation
open CategoryTheory EquivalenceFamilies StructureIdentity.Native
universe u
variable {Γ : Context.{u+1}} (T : Family Γ) {R Q R' Q' : Family (total T)}
theorem app_conjugation (i : R ≅ R') (j : Q ≅ Q') (m : Term (pi T (maps R Q))) :
    app (Term.map (piSecondIso T (functionCongr i j)).hom m) =
      Term.map (functionCongr i j).hom (app m) := rfl
theorem decode_app_conjugation (i : R ≅ R') (j : Q ≅ Q') (m : Term (pi T (maps R Q))) :
    EquivalenceFamilies.decodeMap (app (Term.map (piSecondIso T (functionCongr i j)).hom m)) =
      i.inv ≫ EquivalenceFamilies.decodeMap (app m) ≫ j.hom := rfl
variable {Ξ : Context.{u}} {A B C D : Family Ξ}
theorem cancel_composite (i : A ≅ B) (j : B ≅ C) (k : D ≅ C) (m : Term A) :
    Term.map k.hom (Term.map (i ≪≫ j ≪≫ k.symm).hom m) =
      Term.map j.hom (Term.map i.hom m) := by
  exact Term.map_iso_roundtrip k.symm (Term.map j.hom (Term.map i.hom m))
end SquareKit.Cubical.Presheaf.RecoveryPiMapEvaluation

end PiMapConjugation
