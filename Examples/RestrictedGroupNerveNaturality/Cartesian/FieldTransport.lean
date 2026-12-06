import Examples.RestrictedGroupNerveNaturality.Cartesian.IdentityLoop
import Examples.RestrictedGroupNerveNaturality.Cartesian.WholeFields

/- FieldLineNaturality -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryFieldLine
open CategoryTheory
universe u
variable {Γ : Context.{u}} {R Q : Family (total (interval Γ))}
  (f : R ⟶ Q) (FR : Filling R) (hFR : FR.Lawful) (FQ : Filling Q) (hFQ : FQ.Lawful)
  (x : Term (reindex R (endpointSub Γ false)))
noncomputable def mapComparison : Term (homogeneousPath (reindex Q (endpointSub Γ true))
    (Term.map (Functor.whiskerLeft (endpointSub Γ true).mapElements f) (Term.map (IntervalTransport.map FR (endpoint Γ false) (endpoint Γ true)) x))
    (Term.map (IntervalTransport.map FQ (endpoint Γ false) (endpoint Γ true)) (Term.map (Functor.whiskerLeft (endpointSub Γ false).mapElements f) x))) := by
  let z := Term.map f (IntervalTransport.line FR (endpoint Γ false) (𝟙 Γ) x)
  have hz : Term.reindex z (endpointSub Γ false) =
      Term.map (Functor.whiskerLeft (endpointSub Γ false).mapElements f) x :=
    congrArg (Term.map (Functor.whiskerLeft (endpointSub Γ false).mapElements f))
      (IntervalTransport.line_source FR hFR (endpoint Γ false) (𝟙 Γ) x)
  have ht : Term.reindex z (endpointSub Γ true) =
      Term.map (Functor.whiskerLeft (endpointSub Γ true).mapElements f) (Term.map (IntervalTransport.map FR (endpoint Γ false) (endpoint Γ true)) x) :=
    congrArg (Term.map (Functor.whiskerLeft (endpointSub Γ true).mapElements f))
      (IntervalTransport.map_section FR hFR (endpoint Γ false) (endpoint Γ true) x).symm
  let P := NativeTransportComposition.sectionComparison FQ hFQ z
  exact homogeneousReverse (FQ.reindex (endpointSub Γ true)) (hFQ.reindex _) (pathLam (pathApp P)
    ((pathApp_zero P).trans (congrArg (Term.map (IntervalTransport.map FQ (endpoint Γ false) (endpoint Γ true))) hz))
    ((pathApp_one P).trans ht))
end SquareKit.Cubical.Cartesian.RecoveryFieldLine
end

/- FieldsFamilyIso -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
open CategoryTheory EquivalenceFamilies StructuredIdentity StructuredIdentity.UaComparison
universe u
 theorem along_eq {Ξ : Context.{u}} {C : Family Ξ} {D : Family (total C)}
    (z₀ z₁ w₀ w₁ : Term (sigma C D))
    (p : Term (SigmaPaths.base z₀ z₁)) (q : Term (SigmaPaths.base w₀ w₁))
    (h₀ : z₀ = w₀) (h₁ : z₁ = w₁) (hp : HEq p q) :
    FieldsAlong.family z₀ z₁ p = FieldsAlong.family w₀ w₁ q := by
  cases h₀
  cases h₁
  cases eq_of_heq hp
  rfl
variable {Γ Δ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (z₀ z₁ : Term (sigma A S)) (σ : Δ ⟶ Γ)
noncomputable def comparison :
    reindex (StructuredPaths.fields z₀ z₁) (oldSub z₀ z₁ σ) ≅
      reindex (StructuredPaths.fields (reindexed σ z₀) (reindexed σ z₁)) (newSub z₀ z₁ σ) := by
  let j₀ := fieldsAlongReindexIso (StructuredPaths.liftedZero z₀ z₁) (StructuredPaths.liftedOne z₀ z₁)
    (StructuredPaths.genericBase z₀ z₁) (oldSub z₀ z₁ σ)
  let j₁ := fieldsAlongReindexIso
    (StructuredPaths.liftedZero (reindexed σ z₀) (reindexed σ z₁))
    (StructuredPaths.liftedOne (reindexed σ z₀) (reindexed σ z₁))
    (StructuredPaths.genericBase (reindexed σ z₀) (reindexed σ z₁)) (newSub z₀ z₁ σ)
  have e := along_eq
    (reindexed (oldSub z₀ z₁ σ) (StructuredPaths.liftedZero z₀ z₁))
    (reindexed (oldSub z₀ z₁ σ) (StructuredPaths.liftedOne z₀ z₁))
    (reindexed (newSub z₀ z₁ σ) (StructuredPaths.liftedZero (reindexed σ z₀) (reindexed σ z₁)))
    (reindexed (newSub z₀ z₁ σ) (StructuredPaths.liftedOne (reindexed σ z₀) (reindexed σ z₁)))
    (homogeneousReindex (StructuredPaths.genericBase z₀ z₁) (oldSub z₀ z₁ σ))
    (homogeneousReindex (StructuredPaths.genericBase (reindexed σ z₀) (reindexed σ z₁)) (newSub z₀ z₁ σ))
    (liftedZero_eq z₀ z₁ σ) (liftedOne_eq z₀ z₁ σ) (heq_of_eq (generic_eq z₀ z₁ σ))
  exact j₀ ≪≫ eqToIso e ≪≫ j₁.symm
end SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
end

/- FieldsAlongEvaluation -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
open CategoryTheory StructuredIdentity RecoveryFieldsFamily
universe u
variable {Γ Δ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (z₀ z₁ : Term (sigma A S)) (p : Term (SigmaPaths.base z₀ z₁)) (σ : Δ ⟶ Γ)
 theorem along_evaluation :
    FieldsAlong.evaluation (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ) ≫ liftSub A σ =
      liftSub (interval Γ) σ ≫ FieldsAlong.evaluation z₀ z₁ p := by
  ext I z
  rfl
 theorem along_family :
    reindex (reindex S (FieldsAlong.evaluation z₀ z₁ p)) (liftSub (interval Γ) σ) =
      reindex (reindex S (liftSub A σ))
        (FieldsAlong.evaluation (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ)) :=
  congrArg (reindex S) (along_evaluation z₀ z₁ p σ).symm
end SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
end

/- PathIsoReindexPresentation -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
open CategoryTheory
universe u
variable {Γ Δ : Context.{u}} {F G : Family (total (interval Γ))}
    {a : Term (reindex F (endpointSub Γ false))} {b : Term (reindex F (endpointSub Γ true))}
    {a' : Term (reindex G (endpointSub Γ false))} {b' : Term (reindex G (endpointSub Γ true))}
    (h : F = G) (ha : ∀ x, HEq (a.val x) (a'.val x)) (hb : ∀ x, HEq (b.val x) (b'.val x))
    (σ : Δ ⟶ Γ)
 theorem pathIso_reindex_body (t : Term (reindex (path F a b) σ)) :
    HEq (pathApp (Term.map (pathReindexIso G a' b' σ).hom
      (Term.map (Functor.whiskerLeft σ.mapElements (pathIsoOfEq h ha hb).hom) t)))
    (pathApp (Term.map (pathReindexIso F a b σ).hom t)) := by
  cases h
  have h₀ : a = a' := Term.ext (fun x => eq_of_heq (ha x))
  have h₁ : b = b' := Term.ext (fun x => eq_of_heq (hb x))
  cases h₀
  cases h₁
  rfl
 theorem pathIso_inv_reindex_body (t : Term (reindex (path G a' b') σ)) :
    HEq (pathApp (Term.map (pathReindexIso F a b σ).hom
      (Term.map (Functor.whiskerLeft σ.mapElements (pathIsoOfEq h ha hb).inv) t)))
    (pathApp (Term.map (pathReindexIso G a' b' σ).hom t)) := by
  cases h
  have h₀ : a = a' := Term.ext (fun x => eq_of_heq (ha x))
  have h₁ : b = b' := Term.ext (fun x => eq_of_heq (hb x))
  cases h₀
  cases h₁
  rfl
end SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
end

/- FieldsAlongReindexed -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
open CategoryTheory StructuredIdentity StructuredIdentity.UaComparison RecoveryFieldsFamily
universe u
variable {Γ Δ Θ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (z₀ z₁ : Term (sigma A S)) (p : Term (SigmaPaths.base z₀ z₁)) (σ : Δ ⟶ Γ) (τ : Θ ⟶ Δ)
 theorem fieldsAlong_reindex_body (t : Term (reindex (FieldsAlong.family z₀ z₁ p) (τ ≫ σ))) :
    HEq (pathApp (Term.map (pathReindexIso
      (reindex (reindex S (liftSub A σ)) (FieldsAlong.evaluation (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ)))
      (FieldsAlong.zero (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ))
      (FieldsAlong.one (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ)) τ).hom
      (Term.map (Functor.whiskerLeft τ.mapElements (fieldsAlongReindexIso z₀ z₁ p σ).hom) t)))
      (pathApp (Term.map (pathReindexIso (reindex S (FieldsAlong.evaluation z₀ z₁ p))
        (FieldsAlong.zero z₀ z₁ p) (FieldsAlong.one z₀ z₁ p) (τ ≫ σ)).hom t)) := by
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
  have hh := pathIso_reindex_body
    (F := reindex (reindex S (FieldsAlong.evaluation z₀ z₁ p)) (liftSub (interval Γ) σ))
    (G := reindex (reindex S (liftSub A σ)) (FieldsAlong.evaluation (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ)))
    (a := (Term.reindex (FieldsAlong.zero z₀ z₁ p)) σ)
    (b := (Term.reindex (FieldsAlong.one z₀ z₁ p)) σ)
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
        (Term.sigmaSndOver_val (reindexed σ z₁) _ _ x).symm) τ (Term.map (Functor.whiskerLeft τ.mapElements i.hom) t)
  exact hh
end SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
end

/- FieldsAlongInverseReindexed -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
open CategoryTheory StructuredIdentity StructuredIdentity.UaComparison RecoveryFieldsFamily
universe u
variable {Γ Δ Θ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (z₀ z₁ : Term (sigma A S)) (p : Term (SigmaPaths.base z₀ z₁)) (σ : Δ ⟶ Γ) (τ : Θ ⟶ Δ)
theorem fieldsAlong_inv_reindex_body
    (t : Term (reindex (FieldsAlong.family (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ)) τ)) :
    HEq (pathApp (Term.map (pathReindexIso (reindex S (FieldsAlong.evaluation z₀ z₁ p))
        (FieldsAlong.zero z₀ z₁ p) (FieldsAlong.one z₀ z₁ p) (τ ≫ σ)).hom
        (Term.map (Functor.whiskerLeft τ.mapElements (fieldsAlongReindexIso z₀ z₁ p σ).inv) t)))
      (pathApp (Term.map (pathReindexIso
      (reindex (reindex S (liftSub A σ)) (FieldsAlong.evaluation (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ)))
      (FieldsAlong.zero (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ))
      (FieldsAlong.one (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ)) τ).hom t)) := by
  have h := fieldsAlong_reindex_body z₀ z₁ p σ τ
    (Term.map (Functor.whiskerLeft τ.mapElements (fieldsAlongReindexIso z₀ z₁ p σ).inv) t)
  have hr : Term.map (Functor.whiskerLeft τ.mapElements (fieldsAlongReindexIso z₀ z₁ p σ).hom)
      (Term.map (Functor.whiskerLeft τ.mapElements (fieldsAlongReindexIso z₀ z₁ p σ).inv) t) = t := by
    apply Term.ext
    intro x
    exact congrFun (congrArg (fun f => f.app (τ.mapElements.obj x)) (fieldsAlongReindexIso z₀ z₁ p σ).inv_hom_id) (t.val x)
  rw [hr] at h
  exact h.symm
end SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
end

/- FieldsAlongCast -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
open CategoryTheory StructuredIdentity StructuredIdentity.UaComparison RecoveryFieldsFamily
universe u
theorem along_cast_reindex_body {Γ Δ : Context.{u}} {A : Family Γ} {S : Family (total A)}
    (z₀ z₁ w₀ w₁ : Term (sigma A S))
    (p : Term (SigmaPaths.base z₀ z₁)) (q : Term (SigmaPaths.base w₀ w₁))
    (h₀ : z₀ = w₀) (h₁ : z₁ = w₁) (hp : HEq p q)
    (σ : Δ ⟶ Γ) (t : Term (reindex (FieldsAlong.family z₀ z₁ p) σ)) :
    HEq (pathApp (Term.map (pathReindexIso (reindex S (FieldsAlong.evaluation w₀ w₁ q))
      (FieldsAlong.zero w₀ w₁ q) (FieldsAlong.one w₀ w₁ q) σ).hom
      (Term.map (Functor.whiskerLeft σ.mapElements
        (eqToHom (along_eq z₀ z₁ w₀ w₁ p q h₀ h₁ hp))) t)))
      (pathApp (Term.map (pathReindexIso (reindex S (FieldsAlong.evaluation z₀ z₁ p))
      (FieldsAlong.zero z₀ z₁ p) (FieldsAlong.one z₀ z₁ p) σ).hom t)) := by
  cases h₀
  cases h₁
  cases eq_of_heq hp
  rfl
end SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
end

/- FieldsFamilyBody -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
open CategoryTheory EquivalenceFamilies StructuredIdentity StructuredIdentity.UaComparison RecoveryFieldsPresentation
universe u
attribute [local irreducible] fieldsAlongReindexIso comparison
noncomputable def chartIso {Γ Θ : Context.{u}} {A : Family Γ} {S : Family (total A)}
    (z₀ z₁ : Term (sigma A S)) (τ : Θ ⟶ total (SigmaPaths.base z₀ z₁)) :=
  pathReindexIso
    (reindex (reindex S (liftSub A (projection (SigmaPaths.base z₀ z₁))))
      (FieldsAlong.evaluation (StructuredPaths.liftedZero z₀ z₁) (StructuredPaths.liftedOne z₀ z₁) (StructuredPaths.genericBase z₀ z₁)))
    (FieldsAlong.zero (StructuredPaths.liftedZero z₀ z₁) (StructuredPaths.liftedOne z₀ z₁) (StructuredPaths.genericBase z₀ z₁))
    (FieldsAlong.one (StructuredPaths.liftedZero z₀ z₁) (StructuredPaths.liftedOne z₀ z₁) (StructuredPaths.genericBase z₀ z₁)) τ
theorem comparison_body {Γ Δ Θ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (z₀ z₁ : Term (sigma A S)) (σ : Δ ⟶ Γ)
  (τ : Θ ⟶ total (reindex (SigmaPaths.base z₀ z₁) σ))
  (t : Term (reindex (StructuredPaths.fields z₀ z₁) (τ ≫ oldSub z₀ z₁ σ))) :
    HEq (pathApp (Term.map (chartIso (reindexed σ z₀) (reindexed σ z₁) (τ ≫ newSub z₀ z₁ σ)).hom
      (Term.map (Functor.whiskerLeft τ.mapElements (comparison z₀ z₁ σ).hom) t)))
      (pathApp (Term.map (chartIso z₀ z₁ (τ ≫ oldSub z₀ z₁ σ)).hom t)) :=
  let j₀ := fieldsAlongReindexIso (StructuredPaths.liftedZero z₀ z₁) (StructuredPaths.liftedOne z₀ z₁)
    (StructuredPaths.genericBase z₀ z₁) (oldSub z₀ z₁ σ);
  let _j₁ := fieldsAlongReindexIso
    (StructuredPaths.liftedZero (reindexed σ z₀) (reindexed σ z₁))
    (StructuredPaths.liftedOne (reindexed σ z₀) (reindexed σ z₁))
    (StructuredPaths.genericBase (reindexed σ z₀) (reindexed σ z₁)) (newSub z₀ z₁ σ);
  let e := along_eq
    (reindexed (oldSub z₀ z₁ σ) (StructuredPaths.liftedZero z₀ z₁))
    (reindexed (oldSub z₀ z₁ σ) (StructuredPaths.liftedOne z₀ z₁))
    (reindexed (newSub z₀ z₁ σ) (StructuredPaths.liftedZero (reindexed σ z₀) (reindexed σ z₁)))
    (reindexed (newSub z₀ z₁ σ) (StructuredPaths.liftedOne (reindexed σ z₀) (reindexed σ z₁)))
    (homogeneousReindex (StructuredPaths.genericBase z₀ z₁) (oldSub z₀ z₁ σ))
    (homogeneousReindex (StructuredPaths.genericBase (reindexed σ z₀) (reindexed σ z₁)) (newSub z₀ z₁ σ))
    (liftedZero_eq z₀ z₁ σ) (liftedOne_eq z₀ z₁ σ) (heq_of_eq (generic_eq z₀ z₁ σ))
;
  let t₀ := Term.map (Functor.whiskerLeft τ.mapElements j₀.hom) t;
  let t₁ := Term.map (Functor.whiskerLeft τ.mapElements (eqToHom e)) t₀;
  let h₀ := fieldsAlong_reindex_body (StructuredPaths.liftedZero z₀ z₁) (StructuredPaths.liftedOne z₀ z₁)
    (StructuredPaths.genericBase z₀ z₁) (oldSub z₀ z₁ σ) τ t;
  let hm := along_cast_reindex_body
    (reindexed (oldSub z₀ z₁ σ) (StructuredPaths.liftedZero z₀ z₁))
    (reindexed (oldSub z₀ z₁ σ) (StructuredPaths.liftedOne z₀ z₁))
    (reindexed (newSub z₀ z₁ σ) (StructuredPaths.liftedZero (reindexed σ z₀) (reindexed σ z₁)))
    (reindexed (newSub z₀ z₁ σ) (StructuredPaths.liftedOne (reindexed σ z₀) (reindexed σ z₁)))
    (homogeneousReindex (StructuredPaths.genericBase z₀ z₁) (oldSub z₀ z₁ σ))
    (homogeneousReindex (StructuredPaths.genericBase (reindexed σ z₀) (reindexed σ z₁)) (newSub z₀ z₁ σ))
    (liftedZero_eq z₀ z₁ σ) (liftedOne_eq z₀ z₁ σ) (heq_of_eq (generic_eq z₀ z₁ σ)) τ t₀;
  let h₁ := fieldsAlong_inv_reindex_body
    (StructuredPaths.liftedZero (reindexed σ z₀) (reindexed σ z₁))
    (StructuredPaths.liftedOne (reindexed σ z₀) (reindexed σ z₁))
    (StructuredPaths.genericBase (reindexed σ z₀) (reindexed σ z₁)) (newSub z₀ z₁ σ) τ t₁;
  by
    have hc : Term.map (Functor.whiskerLeft τ.mapElements (comparison z₀ z₁ σ).hom) t =
        Term.map (Functor.whiskerLeft τ.mapElements _j₁.inv) t₁ := by
      unfold comparison
      rfl
    exact (heq_of_eq (congrArg (fun v => pathApp (Term.map
      (chartIso (reindexed σ z₀) (reindexed σ z₁) (τ ≫ newSub z₀ z₁ σ)).hom v)) hc)).trans
      (h₁.trans (hm.trans h₀))
end SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
end

/- FieldsFamilyPoint -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
open CategoryTheory StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (z₀ z₁ : Term (sigma A S)) (p : Term (SigmaPaths.base z₀ z₁)) (σ : Δ ⟶ Γ)
def point := pair (A := reindex (SigmaPaths.base z₀ z₁) σ) (𝟙 Δ) (Term.reindex p σ)
theorem point_old : point z₀ z₁ p σ ≫ oldSub z₀ z₁ σ = σ ≫ pair (A := SigmaPaths.base z₀ z₁) (𝟙 Γ) p := rfl
theorem point_new : point z₀ z₁ p σ ≫ newSub z₀ z₁ σ = pair (A := SigmaPaths.base (reindexed σ z₀) (reindexed σ z₁)) (𝟙 Δ) (homogeneousReindex p σ) := rfl
noncomputable def comparisonAt :
    reindex (reindex (StructuredPaths.fields z₀ z₁) (pair (A := SigmaPaths.base z₀ z₁) (𝟙 Γ) p)) σ ⟶
    reindex (StructuredPaths.fields (reindexed σ z₀) (reindexed σ z₁))
      (pair (A := SigmaPaths.base (reindexed σ z₀) (reindexed σ z₁)) (𝟙 Δ) (homogeneousReindex p σ)) :=
  Functor.whiskerLeft (point z₀ z₁ p σ).mapElements (comparison z₀ z₁ σ).hom
end SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
end

/- FieldsAtReindexed -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
open CategoryTheory StructuredIdentity StructuredIdentity.UaComparison RecoveryFieldsFamily
universe u
variable {Γ Δ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (z₀ z₁ : Term (sigma A S)) (p : Term (SigmaPaths.base z₀ z₁)) (σ : Δ ⟶ Γ)
theorem fieldsAt_reindex_body
    (t : Term (reindex (reindex (StructuredPaths.fields z₀ z₁) (pair (𝟙 Γ) p)) σ)) :
    HEq (pathApp (Term.map (pathReindexIso (reindex S (FieldsAlong.evaluation z₀ z₁ p))
      (FieldsAlong.zero z₀ z₁ p) (FieldsAlong.one z₀ z₁ p) σ).hom
      (Term.map (Functor.whiskerLeft σ.mapElements (fieldsAtIso z₀ z₁ p).hom) t)))
      (pathApp (Term.map (chartIso z₀ z₁ (σ ≫ pair (𝟙 Γ) p)).hom t)) := by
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
  exact pathIso_reindex_body
    (F := reindex (reindex (StructuredPaths.liftedB z₀ z₁) (FieldsAlong.evaluation Z₀ Z₁ P)) (liftSub (interval (total (SigmaPaths.base z₀ z₁))) (pair (𝟙 Γ) p)))
    (G := reindex S (FieldsAlong.evaluation z₀ z₁ p))
    (a := (Term.reindex (FieldsAlong.zero Z₀ Z₁ P)) (pair (𝟙 Γ) p))
    (b := (Term.reindex (FieldsAlong.one Z₀ Z₁ P)) (pair (𝟙 Γ) p))
    (a' := FieldsAlong.zero z₀ z₁ p) (b' := FieldsAlong.one z₀ z₁ p)
    (congrArg (reindex S) (at_evaluation z₀ z₁ p)) h₀ h₁ σ
    (Term.map (Functor.whiskerLeft σ.mapElements i.hom) t)
end SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
end

/- FieldsFamilyEndpoint -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
open CategoryTheory StructuredIdentity StructuredIdentity.UaComparison RecoveryFieldsPresentation
universe u
attribute [local irreducible] comparison fieldsAlongReindexIso
variable {Γ Δ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (z₀ z₁ : Term (sigma A S)) (p : Term (SigmaPaths.base z₀ z₁)) (σ : Δ ⟶ Γ)
theorem comparisonAt_apply
    (t : Term (reindex (reindex (StructuredPaths.fields z₀ z₁) (pair (𝟙 Γ) p)) σ)) :
    Term.map (comparisonAt z₀ z₁ p σ) t = Term.map (fieldsReindexIso z₀ z₁ p σ).hom t := by
  have hn := fieldsAt_body (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ)
    (Term.map (comparisonAt z₀ z₁ p σ) t)
  have hc := comparison_body z₀ z₁ σ (point z₀ z₁ p σ) t
  have ho := fieldsAt_reindex_body z₀ z₁ p σ t
  have hr := fieldsReindex_chart_body z₀ z₁ p σ t
  have hh := hn.trans (hc.trans (ho.symm.trans hr.symm))
  have he := pathApp_injective (eq_of_heq hh)
  have hi := congrArg (Term.map (fieldsAtIso (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ)).inv) he
  simpa only [Term.map_iso_roundtrip] using hi
end SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
end

/- FieldLineEndpoints -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryFieldLine
open CategoryTheory
universe u
variable {Γ : Context.{u}} {R Q : Family (total (interval Γ))}
  (f : R ⟶ Q)
def endpointMap (e : Bool) (X Y : Family Γ)
    (hR : reindex R (endpointSub Γ e) = X) (hQ : reindex Q (endpointSub Γ e) = Y) : X ⟶ Y :=
  eqToHom hR.symm ≫ Functor.whiskerLeft (endpointSub Γ e).mapElements f ≫ eqToHom hQ
noncomputable def mapToComparison
    (FR : Filling R) (hFR : FR.Lawful) (FQ : Filling Q) (hFQ : FQ.Lawful)
    (X₀ X₁ Y₀ Y₁ : Family Γ)
    (hR₀ : reindex R (endpointSub Γ false) = X₀) (hR₁ : reindex R (endpointSub Γ true) = X₁)
    (hQ₀ : reindex Q (endpointSub Γ false) = Y₀) (hQ₁ : reindex Q (endpointSub Γ true) = Y₁)
    (x : Term X₀) :
    Term (homogeneousPath Y₁
      (Term.map (endpointMap f true X₁ Y₁ hR₁ hQ₁) (Term.map (IntervalTransport.mapTo FR (endpoint Γ false) (endpoint Γ true) X₀ X₁ hR₀ hR₁) x))
      (Term.map (IntervalTransport.mapTo FQ (endpoint Γ false) (endpoint Γ true) Y₀ Y₁ hQ₀ hQ₁) (Term.map (endpointMap f false X₀ Y₀ hR₀ hQ₀) x))) := by
  cases hR₀
  cases hR₁
  cases hQ₀
  cases hQ₁
  exact mapComparison f FR hFR FQ hFQ x
end SquareKit.Cubical.Cartesian.RecoveryFieldLine
end

/- FieldAlongNaturality -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldLine
open CategoryTheory NativeTransportComposition
universe u
 theorem castWhisker {Γ Δ : Context.{u}} {R Q : Family Γ} (f : R ⟶ Q)
    {σ τ : Δ ⟶ Γ} (h : σ = τ) :
    eqToHom (congrArg (reindex R) h).symm ≫ Functor.whiskerLeft σ.mapElements f ≫
      eqToHom (congrArg (reindex Q) h) = Functor.whiskerLeft τ.mapElements f := by
  cases h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
variable {Γ : Context.{u}} {A : Family Γ} {R Q : Family (total A)}
  (f : R ⟶ Q) {a b : Term A} (p : Term (homogeneousPath A a b))
 theorem lineMap_zero : endpointSub Γ false ≫ lineMap p = pair (𝟙 Γ) a := by
  ext I z
  exact congrArg (Sigma.mk _) (congrArg (fun t => t.val (Γ.elementsMk I z)) (pathApp_zero p))
 theorem lineMap_one : endpointSub Γ true ≫ lineMap p = pair (𝟙 Γ) b := by
  ext I z
  exact congrArg (Sigma.mk _) (congrArg (fun t => t.val (Γ.elementsMk I z)) (pathApp_one p))
 theorem endpointMap_zero :
    endpointMap (Functor.whiskerLeft (lineMap p).mapElements f) false (fiber R a) (fiber Q a)
      (line_zero R p) (line_zero Q p) = Functor.whiskerLeft (pair (𝟙 Γ) a).mapElements f :=
  castWhisker f (lineMap_zero p)
 theorem endpointMap_one :
    endpointMap (Functor.whiskerLeft (lineMap p).mapElements f) true (fiber R b) (fiber Q b)
      (line_one R p) (line_one Q p) = Functor.whiskerLeft (pair (𝟙 Γ) b).mapElements f :=
  castWhisker f (lineMap_one p)
noncomputable def alongMapComparison
    (FR : Filling R) (hFR : FR.Lawful) (FQ : Filling Q) (hFQ : FQ.Lawful)
    (x : Term (fiber R a)) : Term (homogeneousPath (fiber Q b)
      (Term.map (Functor.whiskerLeft (pair (𝟙 Γ) b).mapElements f) (Term.map (along R p FR) x))
      (Term.map (along Q p FQ) (Term.map (Functor.whiskerLeft (pair (𝟙 Γ) a).mapElements f) x))) := by
  let H := mapToComparison (Functor.whiskerLeft (lineMap p).mapElements f)
    (FR.reindex (lineMap p)) (hFR.reindex _) (FQ.reindex (lineMap p)) (hFQ.reindex _)
    (fiber R a) (fiber R b) (fiber Q a) (fiber Q b)
    (line_zero R p) (line_one R p) (line_zero Q p) (line_one Q p) x
  exact pathLam (pathApp H)
    ((pathApp_zero H).trans (congrArg (fun k => Term.map k (Term.map (along R p FR) x)) (endpointMap_one f p)))
    ((pathApp_one H).trans (congrArg (fun k => Term.map (along Q p FQ) (Term.map k x)) (endpointMap_zero f p)))
end SquareKit.Cubical.Cartesian.RecoveryFieldLine
end

/- AlongBaseMap -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryAlongBaseMap
open CategoryTheory EquivalenceFamilies NativeTransportComposition
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B) (Q : Family (total B))
  {p q : Term A} (h : Term (homogeneousPath A p q)) (FQ : Filling Q)
theorem evaluation : lineMap (homogeneousPathMap f h) = lineMap h ≫ PiDomain.baseMap f := by
  ext I z
  rfl
theorem along_base : along (reindex Q (PiDomain.baseMap f)) h (FQ.reindex (PiDomain.baseMap f)) =
    along Q (homogeneousPathMap f h) FQ := by
  rfl
end SquareKit.Cubical.Cartesian.RecoveryAlongBaseMap
end

/- FieldsTransportReindex -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
open CategoryTheory EquivalenceFamilies StructuredIdentity StructuredIdentity.UaComparison NativeTransportComposition
universe u
variable {Γ Δ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (z₀ z₁ : Term (sigma A S)) (σ : Δ ⟶ Γ)
  {p q : Term (SigmaPaths.base z₀ z₁)} (h : Term (homogeneousPath (SigmaPaths.base z₀ z₁) p q))
def mappedHigher := homogeneousPathMap (baseIso z₀ z₁ σ).hom (homogeneousReindex h σ)
noncomputable def transport_reindex
    (F : Filling (StructuredPaths.fields z₀ z₁)) (hF : F.Lawful)
    (G : Filling (StructuredPaths.fields (reindexed σ z₀) (reindexed σ z₁))) (hG : G.Lawful)
    (t : Term (reindex (reindex (StructuredPaths.fields z₀ z₁) (pair (𝟙 Γ) p)) σ)) :
    Term (homogeneousPath
      (reindex (StructuredPaths.fields (reindexed σ z₀) (reindexed σ z₁)) (pair (𝟙 Δ) (homogeneousReindex q σ)))
      (Term.map (fieldsReindexIso z₀ z₁ q σ).hom
        (Term.map (Functor.whiskerLeft σ.mapElements (along (StructuredPaths.fields z₀ z₁) h F)) t))
      (Term.map (along (StructuredPaths.fields (reindexed σ z₀) (reindexed σ z₁)) (mappedHigher z₀ z₁ σ h) G)
        (Term.map (fieldsReindexIso z₀ z₁ p σ).hom t))) := by
  let H := RecoveryFieldLine.alongMapComparison (comparison z₀ z₁ σ).hom (homogeneousReindex h σ)
    (F.reindex (oldSub z₀ z₁ σ)) (hF.reindex _)
    (G.reindex (newSub z₀ z₁ σ)) (hG.reindex _) t
  have e₀ := comparisonAt_apply z₀ z₁ q σ
    (Term.map (along (reindex (StructuredPaths.fields z₀ z₁) (oldSub z₀ z₁ σ))
      (homogeneousReindex h σ) (F.reindex (oldSub z₀ z₁ σ))) t)
  have e₁ := comparisonAt_apply z₀ z₁ p σ t
  have eold := along_reindex (StructuredPaths.fields z₀ z₁) h F hF σ
  have enew := RecoveryAlongBaseMap.along_base (baseIso z₀ z₁ σ).hom
    (StructuredPaths.fields (reindexed σ z₀) (reindexed σ z₁)) (homogeneousReindex h σ) G
  exact pathLam (pathApp H)
    ((pathApp_zero H).trans (e₀.trans (congrArg (fun m => Term.map (fieldsReindexIso z₀ z₁ q σ).hom (Term.map m t)) eold.symm)))
    ((pathApp_one H).trans ((congrArg (fun x => Term.map (along (reindex (StructuredPaths.fields (reindexed σ z₀) (reindexed σ z₁)) (newSub z₀ z₁ σ))
      (homogeneousReindex h σ) (G.reindex (newSub z₀ z₁ σ))) x) e₁).trans
      (congrArg (fun m => Term.map m (Term.map (fieldsReindexIso z₀ z₁ p σ).hom t)) enew)))
end SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
end

/- FieldsReflReindex -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
open CategoryTheory EquivalenceFamilies StructuredIdentity StructuredIdentity.UaComparison RecoveryFieldsPresentation
universe u
variable {Γ Δ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (a : Term A) (s t : Term (reindex S (pair (𝟙 Γ) a))) (σ : Δ ⟶ Γ)
theorem fieldsRefl_reindex
    (q : Term (reindex (reindex (StructuredPaths.fields (sigmaIntro a s) (sigmaIntro a t))
      (pair (𝟙 Γ) (homogeneousRefl a))) σ)) :
    Term.map (fieldsReflIso (S := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex s σ) (Term.reindex t σ)).hom
      (Term.map (fieldsReindexIso (sigmaIntro a s) (sigmaIntro a t) (homogeneousRefl a) σ).hom q) =
    Term.map (homogeneousReindexIso (reindex S (pair (𝟙 Γ) a)) s t σ).hom
      (Term.map (Functor.whiskerLeft σ.mapElements (fieldsReflIso a s t).hom) q) := by
  apply pathApp_injective
  exact eq_of_heq (fieldsReindex_chart_body (sigmaIntro a s) (sigmaIntro a t) (homogeneousRefl a) σ q)
end SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
end

/- FieldsReflInverseReindex -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
open CategoryTheory EquivalenceFamilies StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (a : Term A) (s t : Term (reindex S (pair (𝟙 Γ) a))) (σ : Δ ⟶ Γ)
theorem fieldsRefl_inv_reindex
    (q : Term (reindex (homogeneousPath (reindex S (pair (𝟙 Γ) a)) s t) σ)) :
    Term.map (fieldsReindexIso (sigmaIntro a s) (sigmaIntro a t) (homogeneousRefl a) σ).hom
      (Term.map (Functor.whiskerLeft σ.mapElements (fieldsReflIso a s t).inv) q) =
    Term.map (fieldsReflIso (S := reindex S (liftSub A σ)) (Term.reindex a σ) (Term.reindex s σ) (Term.reindex t σ)).inv
      (Term.map (homogeneousReindexIso (reindex S (pair (𝟙 Γ) a)) s t σ).hom q) := by
  have h := fieldsRefl_reindex a s t σ
    (Term.map (Functor.whiskerLeft σ.mapElements (fieldsReflIso a s t).inv) q)
  have hr : Term.map (Functor.whiskerLeft σ.mapElements (fieldsReflIso a s t).hom)
      (Term.map (Functor.whiskerLeft σ.mapElements (fieldsReflIso a s t).inv) q) = q := by
    apply Term.ext
    intro x
    exact congrFun (congrArg (fun f => f.app (σ.mapElements.obj x)) (fieldsReflIso a s t).inv_hom_id) (q.val x)
  rw [hr] at h
  have hh := congrArg (Term.map (fieldsReflIso (S := reindex S (liftSub A σ))
    (Term.reindex a σ) (Term.reindex s σ) (Term.reindex t σ)).inv) h
  simpa only [Term.map_iso_roundtrip] using hh
end SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
end
