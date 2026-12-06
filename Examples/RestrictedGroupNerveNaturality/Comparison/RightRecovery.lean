import Examples.RestrictedGroupNerveNaturality.Comparison.RecoveryTriangles
import Examples.RestrictedGroupNerveNaturality.Comparison.RestrictedRecovery

/-! Assembly of the complete right recovery path. -/

section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace Examples.RestrictedGroupNerveComparison.WholeRecoveryAssembly
open CategoryTheory SquareKit.Cubical Cartesian.RecoveryPasting StructuredRecoveryAlignment
variable (G : Type) [Group G] (Γ : Presheaf.Context.{0})
variable (p : Presheaf.Term (Presheaf.homogeneousPath
      (Presheaf.StructureIdentity.Native.objects .carrier (Presheaf.raisedContext Γ))
      (Presheaf.StructureIdentity.Native.objectOf .carrier (sourceCode G Γ) (Pointed.sourcePoint G Γ))
      (Presheaf.StructureIdentity.Native.objectOf .carrier (sourceCode G Γ) (Pointed.sourcePoint G Γ))))
noncomputable def sourceMateCore := fun {τ} H => restrictedFinish (Γ := Γ)
  (codomainFilling G Γ).1 (codomainFilling G Γ).2 (mappedSourceTriangle G Γ p) (τ := τ) H
end Examples.RestrictedGroupNerveComparison.WholeRecoveryAssembly
end

section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryPasting
open CategoryTheory
universe u
variable {Γ : Presheaf.Context.{u}} {X C : Family (raisedContext (restrict Γ))}
    (m : X ⟶ C) (x : Term X)
    {τ : @Term (restrict (Presheaf.raisedContext Γ))
      (@homogeneousPath (restrict (Presheaf.raisedContext Γ)) C (Term.map m x) (Term.map m x))}
    (H : @Term (restrict (Presheaf.raisedContext Γ))
      (@homogeneousPath (restrict (Presheaf.raisedContext Γ))
        (@homogeneousPath (restrict (Presheaf.raisedContext Γ)) C (Term.map m x) (Term.map m x)) τ
        (@homogeneousRefl (restrict (Presheaf.raisedContext Γ)) C (Term.map m x))))
def normalizeMapContext := loopEndpoint (Γ := restrict (Presheaf.raisedContext Γ)) (A := C)
  (b := @Term.map (raisedContext (restrict Γ)) X C m x)
  (c := @Term.map (restrict (Presheaf.raisedContext Γ)) X C m x) rfl H
end SquareKit.Cubical.Cartesian.RecoveryPasting
end

section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryPasting
open CategoryTheory SquareKit.StructureIdentity
open StructureIdentity.Native SmallUniverse StructuredIdentity.UaComparison
universe u
variable {Γ : Presheaf.Context.{u}} (D : Description.{u})
    (a b : raisedContext (restrict Γ) ⟶ smallFamilyCodes.{u})
    (s : Term (StructureIdentity.Native.family D (liftedDecode a)))
    (t : Term (StructureIdentity.Native.family D (liftedDecode b)))
    {X : Family (raisedContext (restrict Γ))}
    (h : X ⟶ StructureIdentity.Native.equivalences D s t)
    (m : X ⟶ homogeneousPath (objects D (raisedContext (restrict Γ))) (objectOf D a s) (objectOf D b t))
    (hm : h ≫ explicitMap D a s b t = m) (x : Term X)
noncomputable def normalizedNamedTail := normalizeMapContext (Γ := Γ) m x
  (namedRestrictedTail D a b s t h m (hm := hm) (x := x))
end SquareKit.Cubical.Cartesian.RecoveryPasting
end

section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace Examples.RestrictedGroupNerveComparison.WholeRecoveryAssembly
open CategoryTheory SquareKit.Cubical Cartesian.RecoveryPasting StructuredRecoveryAlignment
variable (G : Type) [Group G] (Γ : Presheaf.Context.{0})
variable (p : Presheaf.Term (Presheaf.homogeneousPath
      (Presheaf.StructureIdentity.Native.objects .carrier (Presheaf.raisedContext Γ))
      (Presheaf.StructureIdentity.Native.objectOf .carrier (sourceCode G Γ) (Pointed.sourcePoint G Γ))
      (Presheaf.StructureIdentity.Native.objectOf .carrier (sourceCode G Γ) (Pointed.sourcePoint G Γ))))
noncomputable def targetTailNormalized :=
  (normalizedNamedTail (Γ := Γ) .carrier (targetCode G Γ) (targetCode G Γ)
    (Pointed.targetPoint G Γ) (Pointed.targetPoint G Γ)
    (PointedRecordComparison.comparison G Γ) (recordToPath G Γ) (hm := rfl)
    (x := Cartesian.restrictTerm (Presheaf.Term.map
      (B := @Presheaf.StructureIdentity.Native.equivalences (Presheaf.raisedContext Γ) .carrier
        (Presheaf.SmallUniverse.liftedDecode (sourceCode G Γ))
        (Presheaf.SmallUniverse.liftedDecode (sourceCode G Γ))
        (Pointed.sourcePoint G Γ) (Pointed.sourcePoint G Γ))
      (Presheaf.StructuredIdentity.UaComparison.explicitInverse .carrier
        (sourceCode G Γ) (Pointed.sourcePoint G Γ) (sourceCode G Γ) (Pointed.sourcePoint G Γ)) p)))
end Examples.RestrictedGroupNerveComparison.WholeRecoveryAssembly
end

section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace Examples.RestrictedGroupNerveComparison.WholeRecoveryAssembly
open CategoryTheory SquareKit.Cubical Cartesian.RecoveryPasting StructuredRecoveryAlignment
variable (G : Type) [Group G] (Γ : Presheaf.Context.{0})
variable (p : Presheaf.Term (Presheaf.homogeneousPath
      (Presheaf.StructureIdentity.Native.objects .carrier (Presheaf.raisedContext Γ))
      (Presheaf.StructureIdentity.Native.objectOf .carrier (sourceCode G Γ) (Pointed.sourcePoint G Γ))
      (Presheaf.StructureIdentity.Native.objectOf .carrier (sourceCode G Γ) (Pointed.sourcePoint G Γ))))
noncomputable def wholeRight := sourceMateCore G Γ p (targetTailNormalized G Γ p)
end Examples.RestrictedGroupNerveComparison.WholeRecoveryAssembly
end
