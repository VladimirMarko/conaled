import Examples.RestrictedGroupNerveNaturality.Cartesian.IdentityTriangle
import Examples.RestrictedGroupNerveNaturality.Cartesian.RightInverseComparison
import Examples.RestrictedGroupNerveNaturality.Cartesian.PreservationExtension

/- ActualIdentity -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.SeedActualIdentity
open CategoryTheory SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
noncomputable def coherence := fromSuffix a σ (RecoverySuffixK.suffix a σ)
end SquareKit.Cubical.Cartesian.SeedActualIdentity
end

/- ActualLoopComplete -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityLoop
open CategoryTheory SmallUniverse SmallUniverse.NativeUnivalence
universe u
variable {Γ Δ Θ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ) (τ : Θ ⟶ Δ)
noncomputable def uaIdentityCoherence : Term (SeedProbe.identityCoherenceObligation a σ) :=
  SeedActualIdentity.coherence a σ
noncomputable def actualCoherenceComplete :
    Term (homogeneousPath _ (alignedActual a σ τ)
      (StructuredIdentity.UaComparison.identityLoopReindex (σ ≫ a) τ)) :=
  actualCoherence a σ τ (uaIdentityCoherence a σ)
end SquareKit.Cubical.Cartesian.RecoveryIdentityLoop
end

/- FieldTransport -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.IntervalTransport
open CategoryTheory
universe u
variable {Γ Δ : Context.{u}} {A : Family (total (interval Γ))}
theorem mapTo_reindex (F : Filling A) (hF : F.Lawful) (r s : Term (interval Γ))
    (B C : Family Γ) (hr : reindex A (graph r) = B) (hs : reindex A (graph s) = C)
    (σ : Δ ⟶ Γ) :
    Functor.whiskerLeft σ.mapElements (mapTo F r s B C hr hs) =
      mapTo (F.reindex (intervalSub σ)) (Term.reindex r σ) (Term.reindex s σ)
        (reindex B σ) (reindex C σ) (congrArg (fun A => reindex A σ) hr)
        (congrArg (fun A => reindex A σ) hs) := by
  subst B
  subst C
  exact (map_reindex F hF r s σ).symm
end SquareKit.Cubical.Cartesian.IntervalTransport
namespace SquareKit.Cubical.Cartesian.NativeTransportComposition
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} (B : Family (total A))
  {a b : Term A} (p : Term (homogeneousPath A a b))
def fiber (a : Term A) : Family Γ := reindex B (pair (𝟙 Γ) a)
def lineMap : total (interval Γ) ⟶ total A := pair (projection (interval Γ)) (pathApp p)
def line : Family (total (interval Γ)) := reindex B (lineMap p)
theorem line_zero : reindex (line B p) (endpointSub Γ false) = fiber B a :=
  congrArg (fun t => fiber B t) (pathApp_zero p)
theorem line_one : reindex (line B p) (endpointSub Γ true) = fiber B b :=
  congrArg (fun t => fiber B t) (pathApp_one p)
def along (G : Filling B) : fiber B a ⟶ fiber B b :=
  IntervalTransport.mapTo (G.reindex (lineMap p)) (endpoint Γ false) (endpoint Γ true)
    (fiber B a) (fiber B b) (line_zero B p) (line_one B p)
theorem along_reindex {Δ : Context.{u}} (G : Filling B) (hG : G.Lawful) (σ : Δ ⟶ Γ) :
    Functor.whiskerLeft σ.mapElements (along B p G) =
      along (reindex B (liftSub A σ)) (homogeneousReindex p σ) (G.reindex (liftSub A σ)) :=
  IntervalTransport.mapTo_reindex (G.reindex (lineMap p)) (hG.reindex _)
    (endpoint Γ false) (endpoint Γ true) (fiber B a) (fiber B b) (line_zero B p) (line_one B p) σ
noncomputable def sectionComparison {R : Family (total (interval Γ))}
    (F : Filling R) (hF : F.Lawful) (z : Term R) :
    Term (homogeneousPath (reindex R (endpointSub Γ true))
      (Term.map (IntervalTransport.map F (endpoint Γ false) (endpoint Γ true))
        (Term.reindex z (endpointSub Γ false))) (Term.reindex z (endpointSub Γ true))) :=
  IntervalTransport.prescribedLineComparison F hF (endpoint Γ false) (endpoint Γ true)
    (Term.reindex z (endpointSub Γ false)) z rfl
end SquareKit.Cubical.Cartesian.NativeTransportComposition
end

/- AppPath -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryRightInput
universe u
noncomputable def appPath {Γ : Context.{u}} {A : Family Γ} {B : Family (total A)}
    {s t : Term (pi A B)} (p : Term (homogeneousPath (pi A B) s t)) :
    Term (homogeneousPath B (app s) (app t)) :=
  app (Term.map (FunctionPaths.decomposition s t).hom p)
end SquareKit.Cubical.Cartesian.RecoveryRightInput
end

/- EquivalencePathEvaluation -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryEquivalencePathEvaluation
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ : Context.{u}} {A B : Family Γ}
  (e d : Σ f : A ⟶ B, HomotopyEquivalence f)
noncomputable def applyAt
    (H : Term (homogeneousPath (equiv A B) (equivSections A B e) (equivSections A B d)))
    (x : Term A) : Term (homogeneousPath B (Term.map e.1 x) (Term.map d.1 x)) :=
  homogeneousReindex
    (RecoveryRightInput.appPath (homogeneousPathMap (PropositionExtension.first (isEquiv (universalMap A B))) H))
    (pair (𝟙 Γ) x)
end SquareKit.Cubical.Cartesian.RecoveryEquivalencePathEvaluation
end

/- PathIsoPresentation -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
open CategoryTheory
universe u
def pathIsoOfEq {Γ : Context.{u}} {F G : Family (total (interval Γ))}
    {a : Term (reindex F (endpointSub Γ false))} {b : Term (reindex F (endpointSub Γ true))}
    {a' : Term (reindex G (endpointSub Γ false))} {b' : Term (reindex G (endpointSub Γ true))}
    (h : F = G) (ha : ∀ x, HEq (a.val x) (a'.val x)) (hb : ∀ x, HEq (b.val x) (b'.val x)) :
    path F a b ≅ path G a' b' := by
  subst G
  have h₀ : a = a' := Term.ext (fun x => eq_of_heq (ha x))
  have h₁ : b = b' := Term.ext (fun x => eq_of_heq (hb x))
  subst a'
  subst b'
  exact Iso.refl _
variable {Γ : Context.{u}} {F G : Family (total (interval Γ))}
    {a : Term (reindex F (endpointSub Γ false))} {b : Term (reindex F (endpointSub Γ true))}
    {a' : Term (reindex G (endpointSub Γ false))} {b' : Term (reindex G (endpointSub Γ true))}
    (h : F = G) (ha : ∀ x, HEq (a.val x) (a'.val x)) (hb : ∀ x, HEq (b.val x) (b'.val x))
 theorem pathIso_body (p : Term (path F a b)) :
    HEq (pathApp (Term.map (pathIsoOfEq h ha hb).hom p)) (pathApp p) := by
  cases h
  have h₀ : a = a' := Term.ext (fun x => eq_of_heq (ha x))
  have h₁ : b = b' := Term.ext (fun x => eq_of_heq (hb x))
  cases h₀
  cases h₁
  rfl
 theorem pathIso_inv_body (p : Term (path G a' b')) :
    HEq (pathApp (Term.map (pathIsoOfEq h ha hb).inv p)) (pathApp p) := by
  let i := pathIsoOfEq h ha hb
  have P := pathIso_body h ha hb (Term.map i.inv p)
  have E : Term.map i.hom (Term.map i.inv p) = p := Term.map_iso_roundtrip i.symm p
  exact P.symm.trans (heq_of_eq (congrArg pathApp E))
end SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
end

/- PathIsoElement -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
open CategoryTheory
universe u
variable {Γ : Context.{u}} {F G : Family (total (interval Γ))}
    {a : Term (reindex F (endpointSub Γ false))} {b : Term (reindex F (endpointSub Γ true))}
    {a' : Term (reindex G (endpointSub Γ false))} {b' : Term (reindex G (endpointSub Γ true))}
    (h : F = G) (ha : ∀ x, HEq (a.val x) (a'.val x)) (hb : ∀ x, HEq (b.val x) (b'.val x))
theorem pathIso_element {x y : Γ.Elements} (q : (path F a b).obj x) (f : x ⟶ y) (r : (interval Γ).obj y) :
    HEq (((pathIsoOfEq h ha hb).hom.app x q).val.val f r) (q.val.val f r) := by
  cases h
  have h₀ : a = a' := Term.ext (fun x => eq_of_heq (ha x))
  have h₁ : b = b' := Term.ext (fun x => eq_of_heq (hb x))
  cases h₀
  cases h₁
  rfl
end SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
end
