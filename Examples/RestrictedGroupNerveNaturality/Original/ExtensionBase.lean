import SquareKit.Internal.Cubical.StructureMapNaturality.Substitution

section ExtensionBaseProbe
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryExtensionBase
open CategoryTheory StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B) (a : Term A)
  (c : HomotopyContractible A) (d : HomotopyContractible B)
  (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful)
  (Q : Family (total B)) (q : Term (reindex Q (pair (𝟙 Γ) (Term.map f a))))
  (FQ : Filling Q) (hFQ : FQ.Lawful)
noncomputable def basePath :
    Term (homogeneousPath (reindex Q (PiDomain.baseMap f))
      (extendSection c a (reindex Q (PiDomain.baseMap f)) q FA hFA (FQ.reindex (PiDomain.baseMap f)))
      ((extendSection d (Term.map f a) Q q FB hFB FQ).reindex (PiDomain.baseMap f))) :=
  RecoveryIdentityBaseMap.extensionPath A B f a Q q FQ hFQ c d FA hFA FB hFB
variable (R : Family (total A)) (i : R ≅ reindex Q (PiDomain.baseMap f))
  (r : Term (reindex R (pair (𝟙 Γ) a))) (FR : Filling R) (hFR : FR.Lawful)
noncomputable def comparison
    (H : Term (homogeneousPath (reindex Q (pair (𝟙 Γ) (Term.map f a)))
      (RecoveryMotiveTransport.point A a i r) q)) :
    Term (homogeneousPath (reindex Q (PiDomain.baseMap f))
      (Term.map i.hom (extendSection c a R r FA hFA FR))
      ((extendSection d (Term.map f a) Q q FB hFB FQ).reindex (PiDomain.baseMap f))) := by
  let F := FQ.reindex (PiDomain.baseMap f)
  let hF := hFQ.reindex (PiDomain.baseMap f)
  let r' := RecoveryMotiveTransport.point A a i r
  let h₀ := RecoveryExtensionChoices.motiveFillers c a _ r' FA hFA (FR.transport i) F
    (Filling.transport_lawful i FR hFR) hF
  let h₁ := RecoverySeedExtension.seedPath A a _ c FA hFA F hF r' q H
  let h₂ := basePath f a c d FA hFA FB hFB Q q FQ hFQ
  let p := homogeneousConcat F hF h₀ (homogeneousConcat F hF h₁ h₂)
  exact pathLam (pathApp p)
    ((pathApp_zero p).trans (RecoveryMotiveTransport.extendSection_transport A a i r FR c FA hFA).symm)
    (pathApp_one p)
end SquareKit.Cubical.Presheaf.RecoveryExtensionBase

end ExtensionBaseProbe

section ExtensionBaseAt
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryExtensionBase
open CategoryTheory StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B) (a : Term A) (b : Term B)
  (hb : Term.map f a = b) (Q : Family (total B))
def pointIso : reindex Q (pair (𝟙 Γ) (Term.map f a)) ≅ reindex Q (pair (𝟙 Γ) b) :=
  eqToIso (congrArg (fun z => reindex Q (pair (𝟙 Γ) z)) hb)
variable (c : HomotopyContractible A) (d : HomotopyContractible B)
  (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful)
  (q : Term (reindex Q (pair (𝟙 Γ) b))) (FQ : Filling Q) (hFQ : FQ.Lawful)
  (R : Family (total A)) (i : R ≅ reindex Q (PiDomain.baseMap f))
  (r : Term (reindex R (pair (𝟙 Γ) a))) (FR : Filling R) (hFR : FR.Lawful)
noncomputable def comparisonAt
    (H : Term (homogeneousPath (reindex Q (pair (𝟙 Γ) b))
      (Term.map (pointIso f a b hb Q).hom (RecoveryMotiveTransport.point A a i r)) q)) :
    Term (homogeneousPath (reindex Q (PiDomain.baseMap f))
      (Term.map i.hom (extendSection c a R r FA hFA FR))
      ((extendSection d b Q q FB hFB FQ).reindex (PiDomain.baseMap f))) := by
  cases hb
  exact comparison f a c d FA hFA FB hFB Q q FQ hFQ R i r FR hFR H
end SquareKit.Cubical.Presheaf.RecoveryExtensionBase

end ExtensionBaseAt

section ExtensionSections
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryExtensionBase
open CategoryTheory StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B) (a : Term A) (b : Term B)
  (hb : Term.map f a = b) (Q : Family (total B))
variable (c : HomotopyContractible A) (d : HomotopyContractible B)
  (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful)
  (q : Term (reindex Q (pair (𝟙 Γ) b))) (FQ : Filling Q) (hFQ : FQ.Lawful)
  (R : Family (total A)) (i : R ≅ reindex Q (PiDomain.baseMap f))
  (r : Term (reindex R (pair (𝟙 Γ) a))) (FR : Filling R) (hFR : FR.Lawful)
noncomputable def comparisonSections
    (H : Term (homogeneousPath (reindex Q (pair (𝟙 Γ) b))
      (Term.map (pointIso f a b hb Q).hom (RecoveryMotiveTransport.point A a i r)) q))
    (x : Term R) (y : Term Q)
    (hx : x = extendSection c a R r FA hFA FR)
    (hy : y = extendSection d b Q q FB hFB FQ) :
    Term (homogeneousPath (reindex Q (PiDomain.baseMap f))
      (Term.map i.hom x) (y.reindex (PiDomain.baseMap f))) := by
  let P := comparisonAt f a b hb Q c d FA hFA FB hFB q FQ hFQ R i r FR hFR H
  exact pathLam (pathApp P)
    ((pathApp_zero P).trans (congrArg (Term.map i.hom) hx).symm)
    ((pathApp_one P).trans (congrArg (fun t => t.reindex (PiDomain.baseMap f)) hy).symm)
end SquareKit.Cubical.Presheaf.RecoveryExtensionBase

end ExtensionSections
