import Examples.RestrictedGroupNerveNaturality.Comparison.PathPasting

/-! Whole recovery from the selected native triangles. -/

section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryPasting
open CategoryTheory
universe u
noncomputable def vertical {Γ : Context.{u}} {A : Family Γ} (F : Filling A) (hF : F.Lawful)
    {a b : Term A} {p q r : Term (homogeneousPath A a b)}
    (H : Term (homogeneousPath _ p q)) (K : Term (homogeneousPath _ q r)) :=
  homogeneousConcat (pathFilling (F.reindex (projection (interval Γ))) (hF.reindex _) a b)
    (pathFilling_lawful (F.reindex (projection (interval Γ))) (hF.reindex _) a b) H K
noncomputable def reverseHigher {Γ : Context.{u}} {A : Family Γ} (F : Filling A) (hF : F.Lawful)
    {a b : Term A} {p q : Term (homogeneousPath A a b)} (H : Term (homogeneousPath _ p q)) :=
  homogeneousReverse (pathFilling (F.reindex (projection (interval Γ))) (hF.reindex _) a b)
    (pathFilling_lawful (F.reindex (projection (interval Γ))) (hF.reindex _) a b) H
variable {Γ : Context.{u}} {A B : Family Γ} (FA : Filling A) (hFA : FA.Lawful)
    (FB : Filling B) (hFB : FB.Lawful) (f : A ⟶ B)
    {a b : Term A} (p : Term (homogeneousPath A a b))
    (q : Term (homogeneousPath B (Term.map f a) (Term.map f b)))
    (H : Term (homogeneousPath _ (homogeneousPathMap f p) q))
noncomputable def triangleTail : Term (homogeneousPath
    (homogeneousPath B (Term.map f b) (Term.map f b))
    (homogeneousConcat FB hFB (homogeneousPathMap f (homogeneousReverse FA hFA p)) q)
    (homogeneousRefl (Term.map f b))) :=
  vertical FB hFB
    (NativeWhiskering.right FB hFB (PathMapCoherence.reverse FA hFA FB hFB f p) q)
    (vertical FB hFB
      (NativeWhiskering.left FB hFB (homogeneousReverse FB hFB (homogeneousPathMap f p))
        (reverseHigher FB hFB H))
      (reverseCancel FB hFB (homogeneousPathMap f p)))
end SquareKit.Cubical.Cartesian.RecoveryPasting
end

section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryPasting
open CategoryTheory SquareKit.StructureIdentity
open StructureIdentity.Native SmallUniverse StructuredIdentity.UaComparison StructuredChosenTriangle
universe u
variable {Γ : Context.{u+1}} (D : Description.{u}) (a b : Γ ⟶ smallFamilyCodes.{u})
    (s : Term (StructureIdentity.Native.family D (liftedDecode a)))
    (t : Term (StructureIdentity.Native.family D (liftedDecode b)))
    (q : Term (StructureIdentity.Native.equivalences D s t))
noncomputable def structuredTail := triangleTail
  (domainFilling D a b s t).1 (domainFilling D a b s t).2
  (codomainFilling D a b s t).1 (codomainFilling D a b s t).2
  (explicitMap D a s b t) (explicitLeftInverseAt D a s b t q)
  (explicitRightInverseAt D a s b t (Term.map (explicitMap D a s b t) q))
  (triangleNamed D a b s t q)
end SquareKit.Cubical.Cartesian.RecoveryPasting
end

section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace Examples.RestrictedGroupNerveComparison.WholeRecoveryAssembly
open CategoryTheory SquareKit.Cubical Cartesian.RecoveryPasting
open StructuredRecoveryAlignment
variable (G : Type) [Group G] (Γ : Presheaf.Context.{0})
noncomputable def domainFilling := Cartesian.StructuredChosenTriangle.domainFilling .carrier
  (targetCode G Γ) (targetCode G Γ) (Pointed.targetPoint G Γ) (Pointed.targetPoint G Γ)
noncomputable def codomainFilling := Cartesian.StructuredChosenTriangle.codomainFilling .carrier
  (targetCode G Γ) (targetCode G Γ) (Pointed.targetPoint G Γ) (Pointed.targetPoint G Γ)
variable (q : Cartesian.Term (Cartesian.StructureIdentity.Native.equivalences .carrier
  (Pointed.targetPoint G Γ) (Pointed.targetPoint G Γ)))
noncomputable def targetLeft := Cartesian.StructuredIdentity.UaComparison.explicitLeftInverseAt .carrier
  (targetCode G Γ) (Pointed.targetPoint G Γ) (targetCode G Γ) (Pointed.targetPoint G Γ) q
noncomputable def targetRight := Cartesian.StructuredIdentity.UaComparison.explicitRightInverseAt .carrier
  (targetCode G Γ) (Pointed.targetPoint G Γ) (targetCode G Γ) (Pointed.targetPoint G Γ)
  (Cartesian.Term.map (StructuredPathComparison.targetForward G Γ) q)
noncomputable def inverseComparison := Cartesian.homogeneousReverse
  (domainFilling G Γ).1 (domainFilling G Γ).2 (targetLeft G Γ q)
noncomputable def recoveryTail := structuredTail .carrier
  (targetCode G Γ) (targetCode G Γ) (Pointed.targetPoint G Γ) (Pointed.targetPoint G Γ) q
end Examples.RestrictedGroupNerveComparison.WholeRecoveryAssembly
end

section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryPasting
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} (F : Filling A) (hF : F.Lawful)
    {a b : Term A} (α ρ : Term (homogeneousPath A a b))
    (τ : Term (homogeneousPath A b b))
    (H : Term (homogeneousPath _ τ (homogeneousRefl b)))
    (K : Term (homogeneousPath _ ρ α))
noncomputable def finishRight : Term (homogeneousPath (homogeneousPath A a b)
    (homogeneousConcat F hF α τ) ρ) :=
  vertical F hF (NativeWhiskering.left F hF α H)
    (vertical F hF (rightUnit F hF α) (reverseHigher F hF K))
end SquareKit.Cubical.Cartesian.RecoveryPasting
end
