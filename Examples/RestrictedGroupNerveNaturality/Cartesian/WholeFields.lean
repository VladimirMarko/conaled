import SquareKit.Internal.Cubical.StructureMapNaturality.Substitution
import Examples.RestrictedGroupNerveNaturality.Cartesian.IdentityLoop
import Examples.RestrictedGroupNerveNaturality.Cartesian.PreservationExtension

/- FieldsFamilyReindex -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
open CategoryTheory EquivalenceFamilies StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (z₀ z₁ : Term (sigma A S)) (σ : Δ ⟶ Γ)
def reindexed (z : Term (sigma A S)) : Term (sigma (reindex A σ) (reindex S (liftSub A σ))) := Term.reindex z σ
def baseIso : reindex (SigmaPaths.base z₀ z₁) σ ≅ SigmaPaths.base (reindexed σ z₀) (reindexed σ z₁) :=
  homogeneousReindexIso A (sigmaFst z₀) (sigmaFst z₁) σ
def oldSub := liftSub (SigmaPaths.base z₀ z₁) σ
def newSub := PiDomain.baseMap (baseIso z₀ z₁ σ).hom
 theorem liftedZero_eq :
    Term.reindex (StructuredPaths.liftedZero z₀ z₁) (oldSub z₀ z₁ σ) =
    Term.reindex (StructuredPaths.liftedZero (reindexed σ z₀) (reindexed σ z₁)) (newSub z₀ z₁ σ) := rfl
 theorem liftedOne_eq :
    Term.reindex (StructuredPaths.liftedOne z₀ z₁) (oldSub z₀ z₁ σ) =
    Term.reindex (StructuredPaths.liftedOne (reindexed σ z₀) (reindexed σ z₁)) (newSub z₀ z₁ σ) := rfl
 theorem generic_eq :
    homogeneousReindex (StructuredPaths.genericBase z₀ z₁) (oldSub z₀ z₁ σ) =
    homogeneousReindex (StructuredPaths.genericBase (reindexed σ z₀) (reindexed σ z₁)) (newSub z₀ z₁ σ) := by
  apply pathApp_injective
  apply Term.ext
  intro x
  rfl
end SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
end

/- FieldsAlongElement -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
open CategoryTheory StructuredIdentity StructuredIdentity.UaComparison RecoveryFieldsFamily
universe u
variable {Γ Δ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (z₀ z₁ : Term (sigma A S)) (p : Term (SigmaPaths.base z₀ z₁)) (σ : Δ ⟶ Γ)
 theorem fieldsAlong_element {x y : Δ.Elements}
    (t : (reindex (FieldsAlong.family z₀ z₁ p) σ).obj x)
    (f : x ⟶ y) (r : (interval Δ).obj y) :
    HEq (((fieldsAlongReindexIso z₀ z₁ p σ).hom.app x t).val.val f r)
      (((pathReindexIso (reindex S (FieldsAlong.evaluation z₀ z₁ p))
        (FieldsAlong.zero z₀ z₁ p) (FieldsAlong.one z₀ z₁ p) σ).hom.app x t).val.val f r) := by
  let i := pathReindexIso (reindex S (FieldsAlong.evaluation z₀ z₁ p))
    (FieldsAlong.zero z₀ z₁ p) (FieldsAlong.one z₀ z₁ p) σ
  have he : FieldsAlong.evaluation (reindexed σ z₀) (reindexed σ z₁)
      (homogeneousReindex p σ) ≫ liftSub A σ =
      liftSub (interval Γ) σ ≫ FieldsAlong.evaluation z₀ z₁ p := by
    ext I z
    rfl
  let j := pathIsoOfEq
    (a := (Term.reindex (FieldsAlong.zero z₀ z₁ p)) σ) (b := (Term.reindex (FieldsAlong.one z₀ z₁ p)) σ)
    (a' := FieldsAlong.zero (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ))
    (b' := FieldsAlong.one (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ))
    (congrArg (reindex S) he.symm)
    (by
      intro x
      exact (Term.sigmaSndOver_val z₀ _ _ (σ.mapElements.obj x)).trans
        (Term.sigmaSndOver_val (reindexed σ z₀) _ _ x).symm)
    (by
      intro x
      exact (Term.sigmaSndOver_val z₁ _ _ (σ.mapElements.obj x)).trans
        (Term.sigmaSndOver_val (reindexed σ z₁) _ _ x).symm)
  have hj : fieldsAlongReindexIso z₀ z₁ p σ = i ≪≫ j := rfl
  rw [hj]
  unfold j
  exact pathIso_element (congrArg (reindex S) he.symm)
    (by
      intro x
      exact (Term.sigmaSndOver_val z₀ _ _ (σ.mapElements.obj x)).trans
        (Term.sigmaSndOver_val (reindexed σ z₀) _ _ x).symm)
    (by
      intro x
      exact (Term.sigmaSndOver_val z₁ _ _ (σ.mapElements.obj x)).trans
        (Term.sigmaSndOver_val (reindexed σ z₁) _ _ x).symm) (i.hom.app x t) f r
end SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
end

/- FieldsAlongPresentation -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
open CategoryTheory StructuredIdentity StructuredIdentity.UaComparison RecoveryFieldsFamily
universe u
variable {Γ Δ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (z₀ z₁ : Term (sigma A S)) (p : Term (SigmaPaths.base z₀ z₁)) (σ : Δ ⟶ Γ)
 theorem fieldsAlong_body (t : Term (reindex (FieldsAlong.family z₀ z₁ p) σ)) :
    HEq (pathApp (Term.map (fieldsAlongReindexIso z₀ z₁ p σ).hom t))
      (pathApp (Term.map (pathReindexIso (reindex S (FieldsAlong.evaluation z₀ z₁ p))
        (FieldsAlong.zero z₀ z₁ p) (FieldsAlong.one z₀ z₁ p) σ).hom t)) := by
  let i := pathReindexIso (reindex S (FieldsAlong.evaluation z₀ z₁ p))
    (FieldsAlong.zero z₀ z₁ p) (FieldsAlong.one z₀ z₁ p) σ
  have he : FieldsAlong.evaluation (reindexed σ z₀) (reindexed σ z₁)
      (homogeneousReindex p σ) ≫ liftSub A σ =
      liftSub (interval Γ) σ ≫ FieldsAlong.evaluation z₀ z₁ p := by
    ext I z
    rfl
  let j := pathIsoOfEq
    (a := (Term.reindex (FieldsAlong.zero z₀ z₁ p)) σ) (b := (Term.reindex (FieldsAlong.one z₀ z₁ p)) σ)
    (a' := FieldsAlong.zero (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ))
    (b' := FieldsAlong.one (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ))
    (congrArg (reindex S) he.symm)
    (by
      intro x
      exact (Term.sigmaSndOver_val z₀ _ _ (σ.mapElements.obj x)).trans
        (Term.sigmaSndOver_val (reindexed σ z₀) _ _ x).symm)
    (by
      intro x
      exact (Term.sigmaSndOver_val z₁ _ _ (σ.mapElements.obj x)).trans
        (Term.sigmaSndOver_val (reindexed σ z₁) _ _ x).symm)
  have hj : fieldsAlongReindexIso z₀ z₁ p σ = i ≪≫ j := rfl
  rw [hj]
  unfold j
  exact pathIso_body (congrArg (reindex S) he.symm)
    (by
      intro x
      exact (Term.sigmaSndOver_val z₀ _ _ (σ.mapElements.obj x)).trans
        (Term.sigmaSndOver_val (reindexed σ z₀) _ _ x).symm)
    (by
      intro x
      exact (Term.sigmaSndOver_val z₁ _ _ (σ.mapElements.obj x)).trans
        (Term.sigmaSndOver_val (reindexed σ z₁) _ _ x).symm) (Term.map i.hom t)
end SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
end

/- FieldsReindexChart -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
open CategoryTheory StructuredIdentity StructuredIdentity.UaComparison RecoveryFieldsFamily
universe u
variable {Γ Δ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (z₀ z₁ : Term (sigma A S)) (p : Term (SigmaPaths.base z₀ z₁)) (σ : Δ ⟶ Γ)
attribute [local irreducible] fieldsAtIso fieldsAlongReindexIso
 theorem fieldsReindex_square :
    (fieldsReindexIso z₀ z₁ p σ).hom ≫
      (fieldsAtIso (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ)).hom =
    Functor.whiskerLeft σ.mapElements (fieldsAtIso z₀ z₁ p).hom ≫ (fieldsAlongReindexIso z₀ z₁ p σ).hom := by
  unfold fieldsReindexIso
  change ((Functor.whiskerLeft σ.mapElements (fieldsAtIso z₀ z₁ p).hom ≫
    (fieldsAlongReindexIso z₀ z₁ p σ).hom) ≫
    (fieldsAtIso (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ)).inv) ≫
    (fieldsAtIso (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ)).hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
 theorem fieldsReindex_chart
    (t : Term (reindex (reindex (StructuredPaths.fields z₀ z₁) (pair (𝟙 Γ) p)) σ)) :
    Term.map (fieldsAtIso (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ)).hom
      (Term.map (fieldsReindexIso z₀ z₁ p σ).hom t) =
    Term.map (fieldsAlongReindexIso z₀ z₁ p σ).hom
      (Term.map (Functor.whiskerLeft σ.mapElements (fieldsAtIso z₀ z₁ p).hom) t) :=
  congrArg (fun f => Term.map f t) (fieldsReindex_square z₀ z₁ p σ)
 theorem fieldsReindex_chart_body
    (t : Term (reindex (reindex (StructuredPaths.fields z₀ z₁) (pair (𝟙 Γ) p)) σ)) :
    HEq (pathApp (Term.map (fieldsAtIso (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ)).hom
      (Term.map (fieldsReindexIso z₀ z₁ p σ).hom t)))
    (pathApp (Term.map (pathReindexIso (reindex S (FieldsAlong.evaluation z₀ z₁ p))
      (FieldsAlong.zero z₀ z₁ p) (FieldsAlong.one z₀ z₁ p) σ).hom
      (Term.map (Functor.whiskerLeft σ.mapElements (fieldsAtIso z₀ z₁ p).hom) t))) :=
  (heq_of_eq (congrArg pathApp (fieldsReindex_chart z₀ z₁ p σ t))).trans
    (fieldsAlong_body z₀ z₁ p σ _)
end SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
end

/- WholeFieldsValues -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryWholeFields
open CategoryTheory EquivalenceFamilies StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u}} {A : Family Γ} {S : Family (total A)}
def objectReindex (z : Term (sigma A S)) (σ : Δ ⟶ Γ) :
    Term (sigma (reindex A σ) (reindex S (liftSub A σ))) := Term.reindex z σ
variable (z₀ z₁ : Term (sigma A S)) (p : Term (SigmaPaths.base z₀ z₁)) (σ : Δ ⟶ Γ)
variable (q : Term (reindex (StructuredPaths.fields z₀ z₁) (pair (𝟙 Γ) p)))
noncomputable def oldWhole := homogeneousReindex (Term.map (fieldsToWhole z₀ z₁ p) q) σ
noncomputable def newWhole := Term.map
  (fieldsToWhole (objectReindex z₀ σ) (objectReindex z₁ σ) (homogeneousReindex p σ))
  (Term.map (fieldsReindexIso z₀ z₁ p σ).hom (Term.reindex q σ))
theorem whole_value (x : (total (interval Γ)).Elements) :
    HEq ((pathApp (Term.map (fieldsToWhole z₀ z₁ p) q)).val x).2
      ((q.val ((projection (interval Γ)).mapElements.obj x)).val.val
        (extendHom (StructuredPaths.basePathFamily z₀ z₁) (𝟙 _)
          (p.val ((projection (interval Γ)).mapElements.obj x))) x.val.2) := by
  exact StructuredPaths.fieldValue_heq z₀ z₁
    (p.val ((projection (interval Γ)).mapElements.obj x))
    (q.val ((projection (interval Γ)).mapElements.obj x)) (𝟙 _) x.val.2
end SquareKit.Cubical.Cartesian.RecoveryWholeFields
end

/- FieldsAtPresentation -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
open CategoryTheory StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (z₀ z₁ : Term (sigma A S)) (p : Term (SigmaPaths.base z₀ z₁))
theorem at_evaluation :
    liftSub (interval (total (StructuredPaths.basePathFamily z₀ z₁))) (pair (𝟙 Γ) p) ≫
      FieldsAlong.evaluation (StructuredPaths.liftedZero z₀ z₁)
        (StructuredPaths.liftedOne z₀ z₁) (StructuredPaths.genericBase z₀ z₁) ≫
      liftSub A (projection (StructuredPaths.basePathFamily z₀ z₁)) = FieldsAlong.evaluation z₀ z₁ p := by
  ext I z
  apply congrArg (Sigma.mk _)
  exact congrArg (fun f => (p.val (Γ.elementsMk I z.1)).val.val f z.2)
    (Category.id_comp (𝟙 (Γ.elementsMk I z.1)))
noncomputable def atCanonical :=
  pathReindexIso (reindex (StructuredPaths.liftedB z₀ z₁)
    (FieldsAlong.evaluation (StructuredPaths.liftedZero z₀ z₁) (StructuredPaths.liftedOne z₀ z₁)
      (StructuredPaths.genericBase z₀ z₁)))
    (FieldsAlong.zero (StructuredPaths.liftedZero z₀ z₁) (StructuredPaths.liftedOne z₀ z₁)
      (StructuredPaths.genericBase z₀ z₁))
    (FieldsAlong.one (StructuredPaths.liftedZero z₀ z₁) (StructuredPaths.liftedOne z₀ z₁)
      (StructuredPaths.genericBase z₀ z₁)) (pair (𝟙 Γ) p)
theorem fieldsAt_body (t : Term (reindex (StructuredPaths.fields z₀ z₁) (pair (𝟙 Γ) p))) :
    HEq (pathApp (Term.map (fieldsAtIso z₀ z₁ p).hom t))
      (pathApp (Term.map (atCanonical z₀ z₁ p).hom t)) := by
  let i := atCanonical z₀ z₁ p
  let Z₀ := StructuredPaths.liftedZero z₀ z₁
  let Z₁ := StructuredPaths.liftedOne z₀ z₁
  let P := StructuredPaths.genericBase z₀ z₁
  have h₀ : ∀ x, HEq (((Term.reindex (FieldsAlong.zero Z₀ Z₁ P)) (pair (𝟙 Γ) p)).val x)
      ((FieldsAlong.zero z₀ z₁ p).val x) := by
    intro x
    exact (Term.sigmaSndOver_val Z₀ _ _ ((pair (A := SigmaPaths.base z₀ z₁) (𝟙 Γ) p).mapElements.obj x)).trans
      (Term.sigmaSndOver_val z₀ _ _ x).symm
  have h₁ : ∀ x, HEq (((Term.reindex (FieldsAlong.one Z₀ Z₁ P)) (pair (𝟙 Γ) p)).val x)
      ((FieldsAlong.one z₀ z₁ p).val x) := by
    intro x
    exact (Term.sigmaSndOver_val Z₁ _ _ ((pair (A := SigmaPaths.base z₀ z₁) (𝟙 Γ) p).mapElements.obj x)).trans
      (Term.sigmaSndOver_val z₁ _ _ x).symm
  let j := pathIsoOfEq (congrArg (reindex S) (at_evaluation z₀ z₁ p)) h₀ h₁
  have hj : fieldsAtIso z₀ z₁ p = i ≪≫ j := rfl
  rw [hj]
  exact pathIso_body (congrArg (reindex S) (at_evaluation z₀ z₁ p)) h₀ h₁ (Term.map i.hom t)
end SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
end

/- WholeFieldsBody -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryWholeFields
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
end SquareKit.Cubical.Cartesian.RecoveryWholeFields
end

/- FieldsAtElement -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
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
  have h₀ : ∀ x, HEq (((Term.reindex (FieldsAlong.zero Z₀ Z₁ P)) (pair (𝟙 Γ) p)).val x)
      ((FieldsAlong.zero z₀ z₁ p).val x) := by
    intro x
    exact (Term.sigmaSndOver_val Z₀ _ _ ((pair (A := SigmaPaths.base z₀ z₁) (𝟙 Γ) p).mapElements.obj x)).trans
      (Term.sigmaSndOver_val z₀ _ _ x).symm
  have h₁ : ∀ x, HEq (((Term.reindex (FieldsAlong.one Z₀ Z₁ P)) (pair (𝟙 Γ) p)).val x)
      ((FieldsAlong.one z₀ z₁ p).val x) := by
    intro x
    exact (Term.sigmaSndOver_val Z₁ _ _ ((pair (A := SigmaPaths.base z₀ z₁) (𝟙 Γ) p).mapElements.obj x)).trans
      (Term.sigmaSndOver_val z₁ _ _ x).symm
  let j := pathIsoOfEq (congrArg (reindex S) (at_evaluation z₀ z₁ p)) h₀ h₁
  have hj : fieldsAtIso z₀ z₁ p = i ≪≫ j := rfl
  rw [hj]
  exact pathIso_element (congrArg (reindex S) (at_evaluation z₀ z₁ p)) h₀ h₁ (i.hom.app x t) f r
end SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
end

/- WholeFieldsElement -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryWholeFields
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
end SquareKit.Cubical.Cartesian.RecoveryWholeFields
end

/- FieldsReindexElement -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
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
end SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
end

/- WholeFieldsSquare -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryWholeFields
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
end SquareKit.Cubical.Cartesian.RecoveryWholeFields
end

/- WholeFieldsAlign -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryWholeFields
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
end SquareKit.Cubical.Cartesian.RecoveryWholeFields
end

/- ActualWholeSquare -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryActualWhole
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryWholeFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ) (s : Term (liftedDecode a))
noncomputable def oldWholeIso := homogeneousReindexIso (objects .carrier _)
  (sourceObject .carrier a s) (targetObject .carrier a) (oldFields a σ)
noncomputable def newWholeIso := homogeneousReindexIso (objects .carrier _)
  (sourceObject .carrier (σ ≫ a) (Term.reindex s σ)) (targetObject .carrier (σ ≫ a)) (newFields a σ)
noncomputable def wholeAlignment := eqToIso (congrArg₂ (homogeneousPath (objects .carrier _))
  (sourceObject_eq a σ s) (targetObject_eq a σ))
noncomputable def wholeIso := oldWholeIso a σ s ≪≫ wholeAlignment a σ s ≪≫ (newWholeIso a σ s).symm
theorem path_heq : HEq (homogeneousReindex (uaPath .carrier a s) (oldFields a σ))
    (homogeneousReindex (uaPath .carrier (σ ≫ a) (Term.reindex s σ)) (newFields a σ)) :=
  heq_of_eq (uaPath_eq a σ s)
noncomputable def fieldAlignment := eqToIso (fields_eq
  (A := SmallUniverse.family (total (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ))))
  (S := objectFields .carrier (Γ := total (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ))))
  ((Term.reindex (sourceObject .carrier a s)) (oldFields a σ)) ((Term.reindex (targetObject .carrier a)) (oldFields a σ))
  ((Term.reindex (sourceObject .carrier (σ ≫ a) (Term.reindex s σ))) (newFields a σ))
  ((Term.reindex (targetObject .carrier (σ ≫ a))) (newFields a σ))
  (homogeneousReindex (uaPath .carrier a s) (oldFields a σ))
  (homogeneousReindex (uaPath .carrier (σ ≫ a) (Term.reindex s σ)) (newFields a σ))
  (sourceObject_eq a σ s) (targetObject_eq a σ) (path_heq a σ s))
noncomputable def oldFieldIso := fieldsReindexIso (sourceObject .carrier a s) (targetObject .carrier a)
  (uaPath .carrier a s) (oldFields a σ)
noncomputable def newFieldIso := fieldsReindexIso (sourceObject .carrier (σ ≫ a) (Term.reindex s σ))
  (targetObject .carrier (σ ≫ a)) (uaPath .carrier (σ ≫ a) (Term.reindex s σ)) (newFields a σ)
theorem fields_iso : uaFieldsIso a σ s = oldFieldIso a σ s ≪≫ fieldAlignment a σ s ≪≫ (newFieldIso a σ s).symm := rfl
attribute [local irreducible] uaFieldsIso
theorem reconstruction_square :
    Functor.whiskerLeft (oldFields a σ).mapElements
      (fieldsToWhole (sourceObject .carrier a s) (targetObject .carrier a) (uaPath .carrier a s)) ≫
      (wholeIso a σ s).hom =
    (uaFieldsIso a σ s).hom ≫ Functor.whiskerLeft (newFields a σ).mapElements
      (fieldsToWhole (sourceObject .carrier (σ ≫ a) (Term.reindex s σ)) (targetObject .carrier (σ ≫ a))
        (uaPath .carrier (σ ≫ a) (Term.reindex s σ))) := by
  rw [fields_iso]
  have h0 := map_square (sourceObject .carrier a s) (targetObject .carrier a) (uaPath .carrier a s) (oldFields a σ)
  have h1 := align_square (A := SmallUniverse.family (total (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ))))
    (S := objectFields .carrier (Γ := total (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ))))
    _ _ _ _ _ _ (sourceObject_eq a σ s) (targetObject_eq a σ) (path_heq a σ s)
  have h2 := map_square (sourceObject .carrier (σ ≫ a) (Term.reindex s σ)) (targetObject .carrier (σ ≫ a))
    (uaPath .carrier (σ ≫ a) (Term.reindex s σ)) (newFields a σ)
  simp only [wholeIso, oldFieldIso, oldWholeIso, fieldAlignment, wholeAlignment, newFieldIso, newWholeIso]
  exact paste_squares _ _ _ _ (oldFieldIso a σ s) (oldWholeIso a σ s)
    (fieldAlignment a σ s) (wholeAlignment a σ s) (newFieldIso a σ s) (newWholeIso a σ s)
    h0 h1 h2

end SquareKit.Cubical.Cartesian.RecoveryActualWhole
end
