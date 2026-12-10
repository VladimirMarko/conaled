import SquareKit.Internal.Cubical.StructureMapNaturality.Substitution
import Examples.RestrictedGroupNerveNaturality.Original.FieldIdentity
import Examples.RestrictedGroupNerveNaturality.Original.FieldTransport

section FieldsAtInjective
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryFieldsPresentation
open CategoryTheory StructuredIdentity StructuredIdentity.UaComparison
universe u
attribute [local irreducible] fieldsAtIso
theorem fieldsAt_injective_heq {Γ : Context.{u}} {A : Family Γ} {S : Family (total A)}
    (z₀ z₁ w₀ w₁ : Term (sigma A S))
    (p : Term (SigmaPaths.base z₀ z₁)) (q : Term (SigmaPaths.base w₀ w₁))
    (h₀ : z₀ = w₀) (h₁ : z₁ = w₁) (hp : HEq p q)
    (x : Term (reindex (StructuredPaths.fields z₀ z₁) (pair (𝟙 Γ) p)))
    (y : Term (reindex (StructuredPaths.fields w₀ w₁) (pair (𝟙 Γ) q)))
    (H : HEq (pathApp (Term.map (fieldsAtIso z₀ z₁ p).hom x))
      (pathApp (Term.map (fieldsAtIso w₀ w₁ q).hom y))) : HEq x y := by
  cases h₀
  cases h₁
  cases eq_of_heq hp
  exact heq_of_eq (Term.map_injective_of_iso (fieldsAtIso z₀ z₁ p) (pathApp_injective (eq_of_heq H)))
end SquareKit.Cubical.Presheaf.RecoveryFieldsPresentation

end FieldsAtInjective

section FieldsAtAcross
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryFieldsPresentation
open CategoryTheory StructuredIdentity StructuredIdentity.UaComparison
universe u
attribute [local irreducible] fieldsAtIso
theorem fieldsAt_injective_across {Γ : Context.{u}}
    {A B : Family Γ} {S : Family (total A)} {T : Family (total B)}
    (hA : A = B) (hS : HEq S T)
    (z₀ z₁ : Term (sigma A S)) (w₀ w₁ : Term (sigma B T))
    (p : Term (SigmaPaths.base z₀ z₁)) (q : Term (SigmaPaths.base w₀ w₁))
    (h₀ : HEq z₀ w₀) (h₁ : HEq z₁ w₁) (hp : HEq p q)
    (x : Term (reindex (StructuredPaths.fields z₀ z₁) (pair (𝟙 Γ) p)))
    (y : Term (reindex (StructuredPaths.fields w₀ w₁) (pair (𝟙 Γ) q)))
    (H : HEq (pathApp (Term.map (fieldsAtIso z₀ z₁ p).hom x))
      (pathApp (Term.map (fieldsAtIso w₀ w₁ q).hom y))) : HEq x y := by
  cases hA
  cases eq_of_heq hS
  exact fieldsAt_injective_heq z₀ z₁ w₀ w₁ p q (eq_of_heq h₀) (eq_of_heq h₁) hp x y H
end SquareKit.Cubical.Presheaf.RecoveryFieldsPresentation

end FieldsAtAcross

section FieldsReindexStructureComp
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryFieldsFamily
open CategoryTheory
universe u
theorem reindexed_comp {Γ Δ Θ : Context.{u}} {A : Family Γ} {S : Family (total A)}
    (z : Term (sigma A S)) (σ : Δ ⟶ Γ) (τ : Θ ⟶ Δ) :
    HEq (reindexed (A := reindex A σ) (S := reindex S (liftSub A σ)) τ (reindexed σ z))
      (reindexed (A := A) (S := S) (τ ≫ σ) z) :=
  heq_of_eq (Term.reindex_comp z σ τ)
end SquareKit.Cubical.Presheaf.RecoveryFieldsFamily

end FieldsReindexStructureComp

section FieldsReindexComposition
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryFieldsPresentation
open CategoryTheory StructuredIdentity StructuredIdentity.UaComparison RecoveryFieldsFamily
universe u
attribute [local irreducible] fieldsReindexIso fieldsAtIso fieldsAlongReindexIso
variable {Γ Δ Θ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (z₀ z₁ : Term (sigma A S)) (p : Term (SigmaPaths.base z₀ z₁)) (σ : Δ ⟶ Γ) (τ : Θ ⟶ Δ)
theorem fieldsReindex_comp_body
    (t : Term (reindex (reindex (StructuredPaths.fields z₀ z₁) (pair (𝟙 Γ) p)) (τ ≫ σ))) :
    HEq (pathApp (Term.map (fieldsAtIso (reindexed (A := reindex A σ) (S := reindex S (liftSub A σ)) τ (reindexed (A := A) (S := S) σ z₀)) (reindexed (A := reindex A σ) (S := reindex S (liftSub A σ)) τ (reindexed (A := A) (S := S) σ z₁))
      (homogeneousReindex (homogeneousReindex p σ) τ)).hom
      (Term.map (fieldsReindexIso (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ) τ).hom
        (Term.map (Functor.whiskerLeft τ.mapElements (fieldsReindexIso z₀ z₁ p σ).hom) t))))
      (pathApp (Term.map (fieldsAtIso (reindexed (τ ≫ σ) z₀) (reindexed (τ ≫ σ) z₁)
        (homogeneousReindex p (τ ≫ σ))).hom (Term.map (fieldsReindexIso z₀ z₁ p (τ ≫ σ)).hom t))) := by
  let v := Term.map (Functor.whiskerLeft (τ ≫ σ).mapElements (fieldsAtIso z₀ z₁ p).hom) t
  have hL := fieldsReindex_chart_body (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ) τ
    (Term.map (Functor.whiskerLeft τ.mapElements (fieldsReindexIso z₀ z₁ p σ).hom) t)
  have e := congrArg (fun f : reindex (reindex (StructuredPaths.fields z₀ z₁) (pair (𝟙 Γ) p)) σ ⟶
      FieldsAlong.family (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ) => Term.map (Functor.whiskerLeft τ.mapElements f) t)
    (fieldsReindex_square z₀ z₁ p σ)
  have hM := congrArg (fun w => pathApp (Term.map (pathReindexIso
    (reindex (reindex S (liftSub A σ)) (FieldsAlong.evaluation (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ)))
    (FieldsAlong.zero (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ))
    (FieldsAlong.one (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ)) τ).hom w)) e
  have hA := fieldsAlong_reindex_body z₀ z₁ p σ τ v
  have hR := fieldsReindex_chart_body z₀ z₁ p (τ ≫ σ) t
  exact hL.trans ((heq_of_eq hM).trans (hA.trans hR.symm))

theorem fieldsReindex_comp_heq
    (t : Term (reindex (reindex (StructuredPaths.fields z₀ z₁) (pair (𝟙 Γ) p)) (τ ≫ σ))) :
    HEq (Term.map (fieldsReindexIso (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ) τ).hom
      (Term.map (Functor.whiskerLeft τ.mapElements (fieldsReindexIso z₀ z₁ p σ).hom) t))
    (Term.map (fieldsReindexIso z₀ z₁ p (τ ≫ σ)).hom t) := by
  let core := fieldsAt_injective_across
    (A := reindex (reindex A σ) τ) (S := reindex (reindex S (liftSub A σ)) (liftSub (reindex A σ) τ))
    (B := reindex A (τ ≫ σ)) (T := reindex S (liftSub A (τ ≫ σ)))
    rfl HEq.rfl
  let stage := core
    (reindexed (A := reindex A σ) (S := reindex S (liftSub A σ)) τ (reindexed (A := A) (S := S) σ z₀)) (reindexed (A := reindex A σ) (S := reindex S (liftSub A σ)) τ (reindexed (A := A) (S := S) σ z₁))
    (reindexed (τ ≫ σ) z₀) (reindexed (τ ≫ σ) z₁)
    (homogeneousReindex (homogeneousReindex p σ) τ) (homogeneousReindex p (τ ≫ σ))
  have result := stage
    (reindexed_comp z₀ σ τ) (reindexed_comp z₁ σ τ) (heq_of_eq (homogeneousReindex_comp p σ τ))
    _ _ (fieldsReindex_comp_body z₀ z₁ p σ τ t)
  exact result
end SquareKit.Cubical.Presheaf.RecoveryFieldsPresentation

end FieldsReindexComposition

section FieldsReindexCast
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryFieldsPresentation
open CategoryTheory StructuredIdentity StructuredIdentity.UaComparison RecoveryFieldsFamily
universe u
variable {Γ Δ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (z₀ z₁ w₀ w₁ : Term (sigma A S))
  (p : Term (SigmaPaths.base z₀ z₁)) (q : Term (SigmaPaths.base w₀ w₁))
  (h₀ : z₀ = w₀) (h₁ : z₁ = w₁) (hp : HEq p q) (σ : Δ ⟶ Γ)
include h₀ h₁ hp in
theorem fields_reindexed_eq :
    reindex (StructuredPaths.fields (reindexed σ z₀) (reindexed σ z₁)) (pair (𝟙 Δ) (homogeneousReindex p σ)) =
    reindex (StructuredPaths.fields (reindexed σ w₀) (reindexed σ w₁)) (pair (𝟙 Δ) (homogeneousReindex q σ)) := by
  cases h₀
  cases h₁
  cases eq_of_heq hp
  rfl
attribute [local irreducible] fieldsReindexIso
theorem fieldsReindex_cast :
    Functor.whiskerLeft σ.mapElements (eqToHom (RecoveryPointedFields.fields_eq z₀ z₁ w₀ w₁ p q h₀ h₁ hp)) ≫
      (fieldsReindexIso w₀ w₁ q σ).hom =
    (fieldsReindexIso z₀ z₁ p σ).hom ≫ eqToHom (fields_reindexed_eq z₀ z₁ w₀ w₁ p q h₀ h₁ hp σ) := by
  cases h₀
  cases h₁
  cases eq_of_heq hp
  simp only [eqToHom_refl, Category.comp_id]
  change (𝟙 _) ≫ _ = _
  exact Category.id_comp _
end SquareKit.Cubical.Presheaf.RecoveryFieldsPresentation

end FieldsReindexCast

section IdentityFieldOutput
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def fieldsAtPoint :
    reindex (reindex (uaFields .carrier a s) (identityFieldBase .carrier a))
      (liftSub (liftedDecode a) σ) ≅
    reindex (uaFields .carrier (σ ≫ a) (s.reindex σ)) (identityFieldBase .carrier (σ ≫ a)) :=
  Functor.isoWhiskerLeft (RecoverySourceSeed.pointFields a σ).mapElements (RecoveryPointedFields.uaFieldsIso a σ s) ≪≫
    eqToIso (congrArg (reindex (uaFields .carrier (σ ≫ a) (s.reindex σ)))
      (RecoverySourceSeed.new_point_fields a σ))
noncomputable def actualOldFieldOutput
    (q : Term (reindex (identityFieldPath .carrier a s) (liftSub (liftedDecode a) σ))) :=
  Term.map (fieldsAtPoint a s σ).hom
    (Term.map (Functor.whiskerLeft (liftSub (liftedDecode a) σ).mapElements
      (identityFieldEquivalence .carrier a s).1) q)
noncomputable def actualNewFieldOutput
    (q : Term (reindex (identityFieldPath .carrier a s) (liftSub (liftedDecode a) σ))) :=
  Term.map (identityFieldEquivalence .carrier (σ ≫ a) (s.reindex σ)).1
    (Term.map (RecoverySourceSeed.fieldPathComparison a s σ).hom q)
end SquareKit.Cubical.Presheaf.RecoveryIdentityFields

end IdentityFieldOutput

section WholeFieldsValues
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryWholeFields
open CategoryTheory EquivalenceFamilies StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u}} {A : Family Γ} {S : Family (total A)}
def objectReindex (z : Term (sigma A S)) (σ : Δ ⟶ Γ) :
    Term (sigma (reindex A σ) (reindex S (liftSub A σ))) := z.reindex σ
variable (z₀ z₁ : Term (sigma A S)) (p : Term (SigmaPaths.base z₀ z₁)) (σ : Δ ⟶ Γ)
variable (q : Term (reindex (StructuredPaths.fields z₀ z₁) (pair (𝟙 Γ) p)))
noncomputable def oldWhole := homogeneousReindex (Term.map (fieldsToWhole z₀ z₁ p) q) σ
noncomputable def newWhole := Term.map
  (fieldsToWhole (objectReindex z₀ σ) (objectReindex z₁ σ) (homogeneousReindex p σ))
  (Term.map (fieldsReindexIso z₀ z₁ p σ).hom (q.reindex σ))
theorem whole_value (x : (total (interval Γ)).Elements) :
    HEq ((pathApp (Term.map (fieldsToWhole z₀ z₁ p) q)).val x).2
      ((q.val ((projection (interval Γ)).mapElements.obj x)).val.val
        (extendHom (StructuredPaths.basePathFamily z₀ z₁) (𝟙 _)
          (p.val ((projection (interval Γ)).mapElements.obj x))) x.val.2) := by
  exact StructuredPaths.fieldValue_heq z₀ z₁
    (p.val ((projection (interval Γ)).mapElements.obj x))
    (q.val ((projection (interval Γ)).mapElements.obj x)) (𝟙 _) x.val.2
end SquareKit.Cubical.Presheaf.RecoveryWholeFields

end WholeFieldsValues

section WholeFieldsBody
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryWholeFields
open CategoryTheory EquivalenceFamilies StructuredIdentity StructuredIdentity.UaComparison RecoveryFieldsPresentation
universe u
theorem pi_value_heq {Ξ : Context.{u}} {D : Family Ξ} {E : Family (total D)}
    {x y y' : Ξ.Elements} (q : PiElement D E x) (hy : y = y')
    (f : x ⟶ y) (g : x ⟶ y') (hfg : HEq f.hom g.hom)
    {r : D.obj y} {r' : D.obj y'} (hr : HEq r r') : HEq (q.val f r) (q.val g r') := by
  subst y'
  have h : f = g := Functor.Elements.Hom.ext (eq_of_heq hfg)
  subst g
  cases hr
  rfl
variable {Γ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (z₀ z₁ : Term (sigma A S)) (p : Term (SigmaPaths.base z₀ z₁))
  (q : Term (reindex (StructuredPaths.fields z₀ z₁) (pair (𝟙 Γ) p)))
theorem canonical_value (x : (total (interval Γ)).Elements) :
    HEq ((pathApp (Term.map (fieldsToWhole z₀ z₁ p) q)).val x).2
      ((pathApp (Term.map (atCanonical z₀ z₁ p).hom q)).val x) := by
  let y := (projection (interval Γ)).mapElements.obj x
  let B := StructuredPaths.basePathFamily z₀ z₁
  let v := p.val y
  have hv : B.map (𝟙 y) v = v := ConcreteCategory.congr_hom (B.map_id y) v
  exact (whole_value z₀ z₁ p q x).trans
    (pi_value_heq (q.val y).val (congrArg (extendObj B y) hv)
      (extendHom B (𝟙 y) v) ((pair (A := B) (𝟙 Γ) p).mapElements.map (𝟙 y)) HEq.rfl HEq.rfl)
end SquareKit.Cubical.Presheaf.RecoveryWholeFields

end WholeFieldsBody

section FieldsAtElement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryFieldsPresentation
open CategoryTheory StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (z₀ z₁ : Term (sigma A S)) (p : Term (SigmaPaths.base z₀ z₁))
theorem fieldsAt_element {x y : Γ.Elements}
    (t : (reindex (StructuredPaths.fields z₀ z₁) (pair (𝟙 Γ) p)).obj x)
    (f : x ⟶ y) (r : (interval Γ).obj y) :
    HEq (((fieldsAtIso z₀ z₁ p).hom.app x t).val.val f r)
      (((atCanonical z₀ z₁ p).hom.app x t).val.val f r) := by
  let i := atCanonical z₀ z₁ p
  let Z₀ := StructuredPaths.liftedZero z₀ z₁
  let Z₁ := StructuredPaths.liftedOne z₀ z₁
  let P := StructuredPaths.genericBase z₀ z₁
  have h₀ : ∀ x, HEq (((FieldsAlong.zero Z₀ Z₁ P).reindex (pair (𝟙 Γ) p)).val x)
      ((FieldsAlong.zero z₀ z₁ p).val x) := by
    intro x
    exact (Term.sigmaSndOver_val Z₀ _ _ ((pair (A := SigmaPaths.base z₀ z₁) (𝟙 Γ) p).mapElements.obj x)).trans
      (Term.sigmaSndOver_val z₀ _ _ x).symm
  have h₁ : ∀ x, HEq (((FieldsAlong.one Z₀ Z₁ P).reindex (pair (𝟙 Γ) p)).val x)
      ((FieldsAlong.one z₀ z₁ p).val x) := by
    intro x
    exact (Term.sigmaSndOver_val Z₁ _ _ ((pair (A := SigmaPaths.base z₀ z₁) (𝟙 Γ) p).mapElements.obj x)).trans
      (Term.sigmaSndOver_val z₁ _ _ x).symm
  let j := pathIsoOfEq (congrArg (reindex S) (at_evaluation z₀ z₁ p)) h₀ h₁
  have hj : fieldsAtIso z₀ z₁ p = i ≪≫ j := rfl
  rw [hj]
  exact pathIso_element (congrArg (reindex S) (at_evaluation z₀ z₁ p)) h₀ h₁ (i.hom.app x t) f r
end SquareKit.Cubical.Presheaf.RecoveryFieldsPresentation

end FieldsAtElement

section WholeFieldsElement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryWholeFields
open CategoryTheory EquivalenceFamilies StructuredIdentity StructuredIdentity.UaComparison RecoveryFieldsPresentation
universe u
variable {Γ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (z₀ z₁ : Term (sigma A S)) (p : Term (SigmaPaths.base z₀ z₁))
theorem whole_chart_element {x y : Γ.Elements}
    (t : (reindex (StructuredPaths.fields z₀ z₁) (pair (𝟙 Γ) p)).obj x)
    (f : x ⟶ y) (r : (interval Γ).obj y) :
    HEq (((fieldsToWhole z₀ z₁ p).app x t).val.val f r).2
      (((fieldsAtIso z₀ z₁ p).hom.app x t).val.val f r) := by
  let B := StructuredPaths.basePathFamily z₀ z₁
  have hv : B.map f (p.val x) = p.val y := p.property f
  have h : HEq (t.val.val (extendHom B f (p.val x)) r)
      (((atCanonical z₀ z₁ p).hom.app x t).val.val f r) :=
    pi_value_heq t.val (congrArg (extendObj B y) hv)
      (extendHom B f (p.val x)) ((pair (A := B) (𝟙 Γ) p).mapElements.map f) HEq.rfl HEq.rfl
  exact (StructuredPaths.fieldValue_heq z₀ z₁ (p.val x) t f r).trans
    (h.trans (fieldsAt_element z₀ z₁ p t f r).symm)
end SquareKit.Cubical.Presheaf.RecoveryWholeFields

end WholeFieldsElement

section FieldsReindexElement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryFieldsPresentation
open CategoryTheory StructuredIdentity StructuredIdentity.UaComparison RecoveryFieldsFamily RecoveryWholeFields
universe u
variable {Γ Δ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (z₀ z₁ : Term (sigma A S)) (p : Term (SigmaPaths.base z₀ z₁)) (σ : Δ ⟶ Γ)
  {x y : Δ.Elements}
  (t : (reindex (reindex (StructuredPaths.fields z₀ z₁) (pair (𝟙 Γ) p)) σ).obj x)
  (f : x ⟶ y) (r : (interval Δ).obj y)
theorem fieldsReindex_chart_element :
    HEq (((fieldsAtIso (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ)).hom.app x
      ((fieldsReindexIso z₀ z₁ p σ).hom.app x t)).val.val f r)
      (((fieldsAtIso z₀ z₁ p).hom.app (σ.mapElements.obj x) t).val.val (σ.mapElements.map f) r) :=
  (heq_of_eq (congrArg (fun m => (m.app x t).val.val f r) (fieldsReindex_square z₀ z₁ p σ))).trans
    (fieldsAlong_element z₀ z₁ p σ ((fieldsAtIso z₀ z₁ p).hom.app (σ.mapElements.obj x) t) f r)
theorem fieldsReindex_element :
    HEq (((fieldsReindexIso z₀ z₁ p σ).hom.app x t).val.val
      (extendHom (StructuredPaths.basePathFamily (reindexed σ z₀) (reindexed σ z₁)) f
        ((homogeneousReindex p σ).val x)) r)
      (t.val.val (extendHom (StructuredPaths.basePathFamily z₀ z₁) (σ.mapElements.map f)
        (p.val (σ.mapElements.obj x))) r) := by
  let q := (fieldsReindexIso z₀ z₁ p σ).hom.app x t
  have hn := (StructuredPaths.fieldValue_heq (reindexed σ z₀) (reindexed σ z₁)
    ((homogeneousReindex p σ).val x) q f r).symm.trans
      (whole_chart_element (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ) q f r)
  have ho := (whole_chart_element z₀ z₁ p t (σ.mapElements.map f) r).symm.trans
    (StructuredPaths.fieldValue_heq z₀ z₁ (p.val (σ.mapElements.obj x)) t (σ.mapElements.map f) r)
  exact hn.trans ((fieldsReindex_chart_element z₀ z₁ p σ t f r).trans ho)
end SquareKit.Cubical.Presheaf.RecoveryFieldsPresentation

end FieldsReindexElement

section WholeFieldsSquare
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryWholeFields
open CategoryTheory EquivalenceFamilies StructuredIdentity StructuredIdentity.UaComparison RecoveryFieldsPresentation RecoveryFieldsFamily
universe u
variable {Γ Δ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (z₀ z₁ : Term (sigma A S)) (p : Term (SigmaPaths.base z₀ z₁)) (σ : Δ ⟶ Γ)
theorem map_square :
    Functor.whiskerLeft σ.mapElements (fieldsToWhole z₀ z₁ p) ≫
      (homogeneousReindexIso (sigma A S) z₀ z₁ σ).hom =
    (fieldsReindexIso z₀ z₁ p σ).hom ≫
      fieldsToWhole (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ) := by
  apply NatTrans.ext
  funext x
  apply ConcreteCategory.hom_ext
  intro t
  apply Subtype.ext
  apply PiElement.ext
  intro y f r
  apply Sigma.ext
  · rfl
  · exact (whole_chart_element z₀ z₁ p t (σ.mapElements.map f) r).trans
      ((fieldsReindex_chart_element z₀ z₁ p σ t f r).symm.trans
        (whole_chart_element (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ)
          ((fieldsReindexIso z₀ z₁ p σ).hom.app x t) f r).symm)
end SquareKit.Cubical.Presheaf.RecoveryWholeFields

end WholeFieldsSquare

section WholeFieldsInjective
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryWholeFields
open CategoryTheory EquivalenceFamilies StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (z₀ z₁ : Term (sigma A S)) (p : Term (SigmaPaths.base z₀ z₁))
theorem component_injective (x : Γ.Elements) : Function.Injective ((fieldsToWhole z₀ z₁ p).app x) := by
  intro q r h
  have h' := congrArg ((StructuredPaths.wholeIso z₀ z₁).hom.app x) h
  rw [fieldsToWhole_components, fieldsToWhole_components] at h'
  exact eq_of_heq (Sigma.mk.inj_iff.mp h').2
theorem map_injective : Function.Injective (Term.map (fieldsToWhole z₀ z₁ p)) := by
  intro q r h
  apply Term.ext
  intro x
  exact component_injective z₀ z₁ p x (congrArg (fun t => t.val x) h)
end SquareKit.Cubical.Presheaf.RecoveryWholeFields

end WholeFieldsInjective

section WholeFieldsAlign
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryWholeFields
open CategoryTheory EquivalenceFamilies StructuredIdentity StructuredIdentity.UaComparison
universe u v
variable {Γ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (z₀ z₁ w₀ w₁ : Term (sigma A S))
  (p : Term (SigmaPaths.base z₀ z₁)) (q : Term (SigmaPaths.base w₀ w₁))
  (h₀ : z₀ = w₀) (h₁ : z₁ = w₁) (hp : HEq p q)
theorem align_square :
    fieldsToWhole z₀ z₁ p ≫ (eqToIso (congrArg₂ (homogeneousPath (sigma A S)) h₀ h₁)).hom =
    (eqToIso (RecoveryPointedFields.fields_eq z₀ z₁ w₀ w₁ p q h₀ h₁ hp)).hom ≫ fieldsToWhole w₀ w₁ q := by
  cases h₀
  cases h₁
  cases eq_of_heq hp
  rfl
section Pasting
variable {C : Type u} [Category.{v} C] {A₀ B₀ A₁ B₁ A₂ B₂ A₃ B₃ : C}
  (f : A₀ ⟶ B₀) (g : A₁ ⟶ B₁) (h : A₂ ⟶ B₂) (k : A₃ ⟶ B₃)
  (i₀ : A₀ ≅ A₁) (j₀ : B₀ ≅ B₁) (i₁ : A₁ ≅ A₂) (j₁ : B₁ ≅ B₂)
  (i₂ : A₃ ≅ A₂) (j₂ : B₃ ≅ B₂)
theorem paste_squares (h₀ : f ≫ j₀.hom = i₀.hom ≫ g)
    (h₁ : g ≫ j₁.hom = i₁.hom ≫ h) (h₂ : k ≫ j₂.hom = i₂.hom ≫ h) :
    f ≫ (j₀ ≪≫ j₁ ≪≫ j₂.symm).hom = (i₀ ≪≫ i₁ ≪≫ i₂.symm).hom ≫ k := by
  have hm : h ≫ j₂.inv = i₂.inv ≫ k := by
    apply (cancel_mono j₂.hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h₂]
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  change f ≫ (j₀.hom ≫ j₁.hom ≫ j₂.inv) = (i₀.hom ≫ i₁.hom ≫ i₂.inv) ≫ k
  simp only [Category.assoc]
  calc
    _ = i₀.hom ≫ g ≫ j₁.hom ≫ j₂.inv := by
      simpa only [Category.assoc] using congrArg (fun m => m ≫ j₁.hom ≫ j₂.inv) h₀
    _ = i₀.hom ≫ i₁.hom ≫ h ≫ j₂.inv := by
      simpa only [Category.assoc] using congrArg (fun m => i₀.hom ≫ m ≫ j₂.inv) h₁
    _ = _ := by rw [hm]
end Pasting
end SquareKit.Cubical.Presheaf.RecoveryWholeFields

end WholeFieldsAlign

section ActualWholeSquare
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryActualWhole
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryWholeFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ) (s : Term (liftedDecode a))
noncomputable def oldWholeIso := homogeneousReindexIso (objects .carrier _)
  (sourceObject .carrier a s) (targetObject .carrier a) (oldFields a σ)
noncomputable def newWholeIso := homogeneousReindexIso (objects .carrier _)
  (sourceObject .carrier (σ ≫ a) (s.reindex σ)) (targetObject .carrier (σ ≫ a)) (newFields a σ)
noncomputable def wholeAlignment := eqToIso (congrArg₂ (homogeneousPath (objects .carrier _))
  (sourceObject_eq a σ s) (targetObject_eq a σ))
noncomputable def wholeIso := oldWholeIso a σ s ≪≫ wholeAlignment a σ s ≪≫ (newWholeIso a σ s).symm
theorem path_heq : HEq (homogeneousReindex (uaPath .carrier a s) (oldFields a σ))
    (homogeneousReindex (uaPath .carrier (σ ≫ a) (s.reindex σ)) (newFields a σ)) :=
  heq_of_eq (uaPath_eq a σ s)
noncomputable def fieldAlignment := eqToIso (fields_eq
  (A := SmallUniverse.family (total (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ))))
  (S := objectFields .carrier (Γ := total (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ))))
  ((sourceObject .carrier a s).reindex (oldFields a σ)) ((targetObject .carrier a).reindex (oldFields a σ))
  ((sourceObject .carrier (σ ≫ a) (s.reindex σ)).reindex (newFields a σ))
  ((targetObject .carrier (σ ≫ a)).reindex (newFields a σ))
  (homogeneousReindex (uaPath .carrier a s) (oldFields a σ))
  (homogeneousReindex (uaPath .carrier (σ ≫ a) (s.reindex σ)) (newFields a σ))
  (sourceObject_eq a σ s) (targetObject_eq a σ) (path_heq a σ s))
noncomputable def oldFieldIso := fieldsReindexIso (sourceObject .carrier a s) (targetObject .carrier a)
  (uaPath .carrier a s) (oldFields a σ)
noncomputable def newFieldIso := fieldsReindexIso (sourceObject .carrier (σ ≫ a) (s.reindex σ))
  (targetObject .carrier (σ ≫ a)) (uaPath .carrier (σ ≫ a) (s.reindex σ)) (newFields a σ)
theorem fields_iso : uaFieldsIso a σ s = oldFieldIso a σ s ≪≫ fieldAlignment a σ s ≪≫ (newFieldIso a σ s).symm := rfl
attribute [local irreducible] uaFieldsIso
theorem reconstruction_square :
    Functor.whiskerLeft (oldFields a σ).mapElements
      (fieldsToWhole (sourceObject .carrier a s) (targetObject .carrier a) (uaPath .carrier a s)) ≫
      (wholeIso a σ s).hom =
    (uaFieldsIso a σ s).hom ≫ Functor.whiskerLeft (newFields a σ).mapElements
      (fieldsToWhole (sourceObject .carrier (σ ≫ a) (s.reindex σ)) (targetObject .carrier (σ ≫ a))
        (uaPath .carrier (σ ≫ a) (s.reindex σ))) := by
  rw [fields_iso]
  have h0 := map_square (sourceObject .carrier a s) (targetObject .carrier a) (uaPath .carrier a s) (oldFields a σ)
  have h1 := align_square (A := SmallUniverse.family (total (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ))))
    (S := objectFields .carrier (Γ := total (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ))))
    _ _ _ _ _ _ (sourceObject_eq a σ s) (targetObject_eq a σ) (path_heq a σ s)
  have h2 := map_square (sourceObject .carrier (σ ≫ a) (s.reindex σ)) (targetObject .carrier (σ ≫ a))
    (uaPath .carrier (σ ≫ a) (s.reindex σ)) (newFields a σ)
  simp only [wholeIso, oldFieldIso, oldWholeIso, fieldAlignment, wholeAlignment, newFieldIso, newWholeIso]
  exact paste_squares _ _ _ _ (oldFieldIso a σ s) (oldWholeIso a σ s)
    (fieldAlignment a σ s) (wholeAlignment a σ s) (newFieldIso a σ s) (newWholeIso a σ s)
    h0 h1 h2

end SquareKit.Cubical.Presheaf.RecoveryActualWhole

end ActualWholeSquare
