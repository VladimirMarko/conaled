import SquareKit.SmoothNativePrincipalRecovery

/-! Natural structured native/split principal comparison, with both triangle identities. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothNativePrincipalBundle.Comparison
open CategoryTheory ManifoldRealization SmoothNativeGroupoid
open scoped Manifold ContDiff
variable {m n : ℕ} {O A B E F : Type}
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace E] [ChartedSpace (Space m) E] [IsManifold (modelWithCorners m) ∞ E]
  [TopologicalSpace F] [ChartedSpace (Space m) F] [IsManifold (modelWithCorners m) ∞ F]
  {G : Operations O A} [G.Laws] {S : G.Geometry (n := n)}
  (P : Principal (m := m) (B := B) (E := E) G S)

abbrev recovered := Recovery.principal G S (Principal.Realization.toPrincipal P)

/-- Full faithfulness lifts the structured counit to an actual smooth native map. -/
def unitInverse : Map (recovered P) P :=
  Map.Realization.fromSheafMap (Recovery.counitMap G S (Principal.Realization.toPrincipal P))

/-- The native recovery comparison, with smooth inverse and equivariance derived. -/
def unit : Map P (recovered P) := (unitInverse P).inverse

@[simp] theorem unitInverse_realization : Map.Realization.toSheafMap (unitInverse P) =
    (Recovery.counitIso G S (Principal.Realization.toPrincipal P)).hom :=
  Map.Realization.toSheafMap_fromSheafMap _

@[simp] theorem unit_realization : Map.Realization.toSheafMap (unit P) =
    (Recovery.counitIso G S (Principal.Realization.toPrincipal P)).inv := by
  apply (cancel_mono (Recovery.counitIso G S (Principal.Realization.toPrincipal P)).hom).mp
  rw [Iso.inv_hom_id, ← unitInverse_realization]
  change (Map.Realization.toSheafMap (unit P)).comp
    (Map.Realization.toSheafMap (unitInverse P)) = _
  rw [← Map.Realization.toSheafMap_comp]
  change Map.Realization.toSheafMap ((unitInverse P).inverse.comp (unitInverse P)) = _
  rw [Map.inverse_comp, Map.Realization.toSheafMap_ident]
  rfl

@[simp] theorem unit_inverse : (unit P).comp (unitInverse P) = Map.ident P :=
  Map.inverse_comp _
@[simp] theorem inverse_unit : (unitInverse P).comp (unit P) = Map.ident (recovered P) :=
  Map.comp_inverse _

variable {P} {Q : Principal (m := m) (B := B) (E := F) G S}

theorem unit_natural (f : Map P Q) : f.comp (unit Q) =
    (unit P).comp (Recovery.recoverMap G S (Map.Realization.toSheafMap f)) := by
  apply (Map.Realization.homEquiv (P := P) (Q := recovered Q)).injective
  change Map.Realization.toSheafMap _ = Map.Realization.toSheafMap _
  rw [Map.Realization.toSheafMap_comp, Map.Realization.toSheafMap_comp,
    unit_realization, unit_realization, Recovery.recoverMap_realization]
  change (Map.Realization.toSheafMap f : Principal.Realization.toPrincipal P ⟶
      Principal.Realization.toPrincipal Q) ≫
      (Recovery.counitIso G S (Principal.Realization.toPrincipal Q)).inv =
    (Recovery.counitIso G S (Principal.Realization.toPrincipal P)).inv ≫
      ((Recovery.counitIso G S (Principal.Realization.toPrincipal P)).hom ≫
        Map.Realization.toSheafMap f ≫ (Recovery.counitIso G S (Principal.Realization.toPrincipal Q)).inv)
  simp only [Iso.inv_hom_id_assoc]

/-- The first triangle holds as an equality of structured sheaf-bundle maps. -/
theorem unit_counit : Map.Realization.toSheafMap (unit P) ≫
    (Recovery.counitIso G S (Principal.Realization.toPrincipal P)).hom = 𝟙 _ := by
  rw [unit_realization, Iso.inv_hom_id]

/-- The second triangle holds as an equality of actual smooth equivariant maps. -/
theorem counit_unit
    (T : SheafGroupoid.Bundle.Principal (SmoothNativeGroupoid.Realization.operations G S) (object m B)) :
    (unit (Recovery.principal G S T)).comp (Recovery.recoverMap G S (Recovery.counitMap G S T)) =
      Map.ident (Recovery.principal G S T) := by
  apply (Map.Realization.homEquiv (P := Recovery.principal G S T) (Q := Recovery.principal G S T)).injective
  change Map.Realization.toSheafMap _ = Map.Realization.toSheafMap _
  rw [Map.Realization.toSheafMap_comp, unit_realization,
    Recovery.recoverMap_realization, Map.Realization.toSheafMap_ident]
  change (Recovery.counitIso G S (Principal.Realization.toPrincipal (Recovery.principal G S T))).inv ≫
    ((Recovery.counitIso G S (Principal.Realization.toPrincipal (Recovery.principal G S T))).hom ≫
      (Recovery.counitIso G S T).hom ≫ (Recovery.counitIso G S T).inv) = 𝟙 _
  simp only [Iso.inv_hom_id_assoc, Iso.hom_inv_id]

end SquareKit.SmoothNativePrincipalBundle.Comparison
