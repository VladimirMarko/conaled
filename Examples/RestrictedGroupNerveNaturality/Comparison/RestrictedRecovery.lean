import Examples.RestrictedGroupNerveNaturality.Comparison.RecoveryTriangles

/-! Restriction and endpoint transport for whole recovery. -/

section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryPasting
universe u
variable {Γ : Presheaf.Context.{u}}
    {A : Family (raisedContext (restrict Γ))} {a b : Term A}
    {p q : Term (homogeneousPath A a b)}
def raisedToRestrictedHigher
    (H : Term (homogeneousPath (homogeneousPath A a b) p q)) :
    @Term (restrict (Presheaf.raisedContext Γ))
      (homogeneousPath (Γ := restrict (Presheaf.raisedContext Γ))
        (homogeneousPath (Γ := restrict (Presheaf.raisedContext Γ)) A a b) p q) := H
end SquareKit.Cubical.Cartesian.RecoveryPasting
end

section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryPasting
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B C : Family Γ}
    (h : A ⟶ B) (f : B ⟶ C) (x : Term A)
    {p q : Term (homogeneousPath C (Term.map f (Term.map h x)) (Term.map f (Term.map h x)))}
def atComposedPoint (H : Term (homogeneousPath _ p q)) :
    Term (homogeneousPath
      (homogeneousPath C (Term.map (h ≫ f) x) (Term.map (h ≫ f) x)) p q) := H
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
    {X : Family Γ} (h : X ⟶ StructureIdentity.Native.equivalences D s t) (x : Term X)
noncomputable def structuredComposedTail := atComposedPoint h (explicitMap D a s b t) x
  (structuredTail D a b s t (Term.map h x))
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
    (h : X ⟶ StructureIdentity.Native.equivalences D s t) (x : Term X)
noncomputable def restrictedComposedTail := raisedToRestrictedHigher (Γ := Γ)
  (structuredComposedTail D a b s t h x)
end SquareKit.Cubical.Cartesian.RecoveryPasting
end

section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryPasting
universe u
variable {Γ : Presheaf.Context.{u}} {A : Family (raisedContext (restrict Γ))}
    (F : Filling A) (hF : F.Lawful)
    {a b : @Term (restrict (Presheaf.raisedContext Γ)) A}
    {α ρ : @Term (restrict (Presheaf.raisedContext Γ))
      (@homogeneousPath (restrict (Presheaf.raisedContext Γ)) A a b)}
    (K : @Term (restrict (Presheaf.raisedContext Γ))
      (@homogeneousPath (restrict (Presheaf.raisedContext Γ))
        (@homogeneousPath (restrict (Presheaf.raisedContext Γ)) A a b) ρ α))
    {τ : @Term (restrict (Presheaf.raisedContext Γ))
      (@homogeneousPath (restrict (Presheaf.raisedContext Γ)) A b b)}
    (H : @Term (restrict (Presheaf.raisedContext Γ))
      (@homogeneousPath (restrict (Presheaf.raisedContext Γ))
        (@homogeneousPath (restrict (Presheaf.raisedContext Γ)) A b b) τ
        (@homogeneousRefl (restrict (Presheaf.raisedContext Γ)) A b)))
noncomputable def restrictedFinish :=
  @finishRight (restrict (Presheaf.raisedContext Γ)) A F hF a b α ρ τ H K
end SquareKit.Cubical.Cartesian.RecoveryPasting
end

section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryPasting
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} {b c : Term A}
theorem loopIso_refl (e : b = c) :
    Term.map (PathMapCoherence.endpointIso e e).hom (homogeneousRefl b) = homogeneousRefl c := by
  cases e
  apply pathApp_injective
  rfl
def loopEndpoint (e : b = c) {τ : Term (homogeneousPath A b b)}
    (H : Term (homogeneousPath _ τ (homogeneousRefl b))) :
    Term (homogeneousPath (homogeneousPath A c c)
      (Term.map (PathMapCoherence.endpointIso e e).hom τ) (homogeneousRefl c)) :=
  Term.map (PathMapCoherence.endpointIso rfl (loopIso_refl e)).hom
    (homogeneousPathMap (PathMapCoherence.endpointIso e e).hom H)
end SquareKit.Cubical.Cartesian.RecoveryPasting
namespace SquareKit.Cubical.Cartesian.RecoveryPasting
universe u
variable {Γ : Presheaf.Context.{u}} {A : Family (raisedContext (restrict Γ))} {b : Term A}
def restrictedLoop (τ : Term (homogeneousPath A b b)) :
    @Term (restrict (Presheaf.raisedContext Γ))
      (@homogeneousPath (restrict (Presheaf.raisedContext Γ)) A b b) := τ
def restrictedContraction {τ : Term (homogeneousPath A b b)}
    (H : Term (homogeneousPath _ τ (homogeneousRefl b))) :
    @Term (restrict (Presheaf.raisedContext Γ))
      (@homogeneousPath (restrict (Presheaf.raisedContext Γ))
        (@homogeneousPath (restrict (Presheaf.raisedContext Γ)) A b b)
        (restrictedLoop τ) (@homogeneousRefl (restrict (Presheaf.raisedContext Γ)) A b)) := H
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
include hm in
theorem namedPoint : Term.map (explicitMap D a s b t) (Term.map h x) = Term.map m x :=
  (show Term.map (explicitMap D a s b t) (Term.map h x) = Term.map (h ≫ explicitMap D a s b t) x from rfl).trans
    (congrArg (fun n => Term.map n x) hm)
noncomputable def namedRestrictedTail := restrictedContraction (Γ := Γ)
  (loopEndpoint (namedPoint D a b s t h m (hm := hm) (x := x))
    (structuredTail D a b s t (Term.map h x)))
end SquareKit.Cubical.Cartesian.RecoveryPasting
end
