import SquareKit.SmoothNativePrincipalMaps
import SquareKit.SmoothGroupoidBundlePrincipality

/-! Native principal bundles recovered from arbitrary split bundles by varying-model gluing. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothNativePrincipalBundle.Recovery
open CategoryTheory ManifoldRealization SmoothEtalePullback SmoothNativeGroupoid
open scoped Manifold ContDiff
variable {m n : ℕ} {O A B : Type}
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  (G : Operations O A) [G.Laws] (S : G.Geometry (n := n))

abbrev objectsIso : object n O ≅ (SmoothNativeGroupoid.Realization.operations G S).objects := Iso.refl _
abbrev arrowsIso : object n A ≅ (SmoothNativeGroupoid.Realization.operations G S).arrows := Iso.refl _
theorem target_compat : map G.target S.target_etale.contMDiff ≫ (objectsIso G S).hom =
    (arrowsIso G S).hom ≫ (SmoothNativeGroupoid.Realization.operations G S).target := by simp; rfl

variable (P : SheafGroupoid.Bundle.Principal (SmoothNativeGroupoid.Realization.operations G S) (object m B))

/-- The total manifold is derived by the previously proved varying-model gluing theorem. -/
abbrev Total := SmoothGroupoidBundleRealization.Total (objectsIso G S) (arrowsIso G S)
  G.target S.target_etale (target_compat G S) P
abbrev totalIso := SmoothGroupoidBundleRealization.realizationIso (objectsIso G S) (arrowsIso G S)
  G.target S.target_etale (target_compat G S) P
abbrev projection := SmoothGroupoidBundleRealization.projection (objectsIso G S) (arrowsIso G S)
  G.target S.target_etale (target_compat G S) P
abbrev projection_etale := SmoothGroupoidBundleRealization.projection_etale (objectsIso G S) (arrowsIso G S)
  G.target S.target_etale (target_compat G S) P
abbrev anchor := SmoothGroupoidBundleRealization.anchor (objectsIso G S) (arrowsIso G S)
  G.target S.target_etale (target_compat G S) P
abbrev anchor_smooth := SmoothGroupoidBundleRealization.anchor_smooth (objectsIso G S) (arrowsIso G S)
  G.target S.target_etale (target_compat G S) P
abbrev ActionDomain := Model (anchor_smooth G S P) S.target_etale
abbrev actionDomainIso := SmoothGroupoidBundleRealization.actionDomainIso (objectsIso G S) (arrowsIso G S)
  G.target S.target_etale (target_compat G S) P
abbrev action := SmoothGroupoidBundleRealization.action (objectsIso G S) (arrowsIso G S)
  G.target S.target_etale (target_compat G S) P
abbrev action_smooth := SmoothGroupoidBundleRealization.action_smooth (objectsIso G S) (arrowsIso G S)
  G.target S.target_etale (target_compat G S) P

theorem action_invariant (z : ActionDomain G S P) :
    projection G S P (action G S P z) = projection G S P z.val.1 := by
  have h := (SmoothGroupoidBundleRealization.actionPairing (objectsIso G S) (arrowsIso G S)
    G.target S.target_etale (target_compat G S) P z).property
  change (fun r : Total G S P × Total G S P => projection G S P r.1 = projection G S P r.2)
    (SmoothGroupoidBundleRealization.actionPairing (objectsIso G S) (arrowsIso G S)
      G.target S.target_etale (target_compat G S) P z).val at h
  rw [SmoothGroupoidBundleRealization.actionPairing_apply] at h
  exact h

theorem actionDomainIso_arrow :
    (actionDomainIso G S P).hom ≫ SheafGroupoid.Bundle.regularArrowProjection
      (SmoothNativeGroupoid.Realization.operations G S) (SheafGroupoid.Bundle.localObject P) =
      map (fun z : ActionDomain G S P => z.val.2)
        (model_second_smooth (anchor_smooth G S P) S.target_etale) := by
  let hf := anchor_smooth G S P
  let ht := S.target_etale
  let := SmoothTransversePullback.chartedSpace hf ht.contMDiff
    (transverse (anchor G S P) ht)
  let := SmoothTransversePullback.isManifold hf ht.contMDiff
    (transverse (anchor G S P) ht)
  change (map (fromModel hf ht) (fromModel_smooth hf ht) ≫
    (regularRealizationIso (objectsIso G S) (arrowsIso G S) (totalIso G S P)
      (SheafGroupoid.Bundle.localObject P) (anchor G S P) hf G.target ht
      (nativeObject_equation (objectsIso G S) (totalIso G S P)
        (SheafGroupoid.Bundle.localObject P)) (target_compat G S)).hom) ≫ _ = _
  rw [Category.assoc, regularRealizationIso_arrow, ← Category.assoc]
  change (map (fromModel hf ht) (fromModel_smooth hf ht) ≫
    map SmoothTransversePullback.snd
      (SmoothTransversePullback.smooth_snd hf ht.contMDiff (transverse (anchor G S P) ht))) ≫ 𝟙 _ = _
  rw [Category.comp_id, ← map_comp]
  rfl

theorem anchor_equation : map (anchor G S P) (anchor_smooth G S P) =
    (totalIso G S P).hom ≫ SheafGroupoid.Bundle.anchor P := by
  simpa using SmoothGroupoidBundleRealization.realizationIso_anchor
    (objectsIso G S) (arrowsIso G S) G.target S.target_etale (target_compat G S) P

theorem action_anchor (z : ActionDomain G S P) :
    anchor G S P (action G S P z) = G.source z.val.2 := by
  have he : map (anchor G S P ∘ action G S P)
      ((anchor_smooth G S P).comp (action_smooth G S P)) =
      map (G.source ∘ fun q : ActionDomain G S P => q.val.2)
        (S.source_etale.contMDiff.comp
          (model_second_smooth (anchor_smooth G S P) S.target_etale)) := by
    rw [map_comp (action G S P) (anchor G S P) (action_smooth G S P) (anchor_smooth G S P),
      anchor_equation, ← Category.assoc]
    rw [SmoothGroupoidBundleRealization.action_realization, Category.assoc,
      SmoothGroupoidBundleRealization.actionSheaf_anchor, ← Category.assoc, actionDomainIso_arrow]
    exact (map_comp (fun q : ActionDomain G S P => q.val.2) G.source
      (model_second_smooth (anchor_smooth G S P) S.target_etale) S.source_etale.contMDiff).symm
  exact congrFun (map_injective _ _ he) z

def unitPair (e : Total G S P) : ActionDomain G S P :=
  ⟨(e,G.unit (anchor G S P e)), (Operations.Laws.unit_target (G := G) _).symm⟩

theorem unitPair_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (unitPair G S P) :=
  modelLift_smooth (anchor_smooth G S P) S.target_etale id (G.unit ∘ anchor G S P)
    (fun _e => (Operations.Laws.unit_target (G := G) _).symm) contMDiff_id
    (S.unit_smooth.comp (anchor_smooth G S P)).continuous

theorem unitPair_realization : map (unitPair G S P) (unitPair_smooth G S P) ≫
    (actionDomainIso G S P).hom = (totalIso G S P).hom ≫
      SheafGroupoid.Bundle.regularIdentitySection
        (SmoothNativeGroupoid.Realization.operations G S) (SheafGroupoid.Bundle.localObject P) := by
  apply (SheafGroupoid.Bundle.regular_isPullback
    (SmoothNativeGroupoid.Realization.operations G S) (SheafGroupoid.Bundle.localObject P)).hom_ext
  · rw [Category.assoc, SmoothGroupoidBundleRealization.actionDomainIso_projection, ← Category.assoc,
      ← map_comp]
    change map id contMDiff_id ≫ _ = _
    rw [map_id, Category.id_comp]
    ext U x
    rfl
  · rw [Category.assoc, actionDomainIso_arrow, ← map_comp]
    have hu : SheafGroupoid.Bundle.regularIdentitySection
        (SmoothNativeGroupoid.Realization.operations G S) (SheafGroupoid.Bundle.localObject P) ≫
        SheafGroupoid.Bundle.regularArrowProjection
          (SmoothNativeGroupoid.Realization.operations G S) (SheafGroupoid.Bundle.localObject P) =
        SheafGroupoid.Bundle.anchor P ≫ (SmoothNativeGroupoid.Realization.operations G S).unit := by
      ext U x
      rfl
    rw [Category.assoc, hu, ← Category.assoc, ← anchor_equation]
    exact map_comp (anchor G S P) G.unit (anchor_smooth G S P) S.unit_smooth

theorem action_unit (e : Total G S P) : action G S P (unitPair G S P e) = e := by
  have he : map (action G S P ∘ unitPair G S P)
      ((action_smooth G S P).comp (unitPair_smooth G S P)) = map id contMDiff_id := by
    apply (cancel_mono (totalIso G S P).hom).mp
    rw [map_comp (unitPair G S P) (action G S P) (unitPair_smooth G S P) (action_smooth G S P),
      map_id, Category.assoc, SmoothGroupoidBundleRealization.action_realization,
      ← Category.assoc, unitPair_realization, Category.assoc,
      SmoothGroupoidBundleRealization.actionSheaf_unit, Category.comp_id, Category.id_comp]
  exact congrFun (map_injective _ _ he) e

theorem unique_arrows : Pairing.UniqueArrows (p := projection G S P)
    (anchor_smooth G S P) S.target_etale (action G S P) := by
  intro x y hxy
  let z : SmoothGroupoidBundleRealization.EqualBase (objectsIso G S) (arrowsIso G S)
      G.target S.target_etale (target_compat G S) P := ⟨(x,y),hxy⟩
  let d := SmoothGroupoidBundleRealization.division (objectsIso G S) (arrowsIso G S)
    G.target S.target_etale (target_compat G S) P z
  have hd : anchor G S P y = G.target d :=
    (SmoothGroupoidBundleRealization.division_target (objectsIso G S) (arrowsIso G S)
      G.target S.target_etale (target_compat G S) P z).symm
  refine ⟨⟨d,hd⟩, ?_, ?_⟩
  · have hl : (⟨(y,d),hd⟩ : ActionDomain G S P) =
        SmoothGroupoidBundleRealization.divisionLift (objectsIso G S) (arrowsIso G S)
          G.target S.target_etale (target_compat G S) P z := by
      apply Subtype.ext
      exact Prod.ext (SmoothGroupoidBundleRealization.divisionLift_first
        (objectsIso G S) (arrowsIso G S) G.target S.target_etale (target_compat G S) P z).symm rfl
    change action G S P ⟨(y,d),hd⟩ = x
    rw [hl]
    exact SmoothGroupoidBundleRealization.division_spec (objectsIso G S) (arrowsIso G S)
      G.target S.target_etale (target_compat G S) P z
  · intro g hg
    apply Subtype.ext
    exact SmoothGroupoidBundleRealization.division_unique (objectsIso G S) (arrowsIso G S)
      G.target S.target_etale (target_compat G S) P z ⟨(y,g.val),g.property⟩ rfl hg

abbrev mixedAnchor : ActionDomain G S P → O := fun q => G.source q.val.2
abbrev mixedAnchor_smooth := S.source_etale.contMDiff.comp
  (model_second_smooth (anchor_smooth G S P) S.target_etale)
abbrev Mixed := Model (mixedAnchor_smooth G S P) S.target_etale
abbrev mixedFirst : Mixed G S P → ActionDomain G S P := fun q => q.val.1
abbrev mixedLast : Mixed G S P → A := fun q => q.val.2
theorem mixedFirst_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (mixedFirst G S P) :=
  (sheets (mixedAnchor_smooth G S P) S.target_etale).smooth_proj
theorem mixedLast_smooth : ContMDiff (modelWithCorners m) (modelWithCorners n) ∞ (mixedLast G S P) :=
  model_second_smooth (mixedAnchor_smooth G S P) S.target_etale

theorem mixedAnchor_equation : map (mixedAnchor G S P) (mixedAnchor_smooth G S P) =
    (actionDomainIso G S P).hom ≫ SheafGroupoid.Bundle.anchor (SheafGroupoid.Bundle.ActionDomain P) := by
  have ha : SheafGroupoid.Bundle.anchor (SheafGroupoid.Bundle.ActionDomain P) =
      SheafGroupoid.Bundle.regularArrowProjection
        (SmoothNativeGroupoid.Realization.operations G S) (SheafGroupoid.Bundle.localObject P) ≫
          (SmoothNativeGroupoid.Realization.operations G S).source := by
    ext U z
    exact (congrArg Prod.fst z.2.property).symm
  rw [ha, ← Category.assoc, actionDomainIso_arrow]
  exact map_comp _ _ (model_second_smooth (anchor_smooth G S P) S.target_etale) S.source_etale.contMDiff

theorem mixed_compatible : (map (mixedFirst G S P) (mixedFirst_smooth G S P) ≫
      (actionDomainIso G S P).hom) ≫ (SheafGroupoid.Bundle.localObject (SheafGroupoid.Bundle.ActionDomain P)).map =
    map (mixedLast G S P) (mixedLast_smooth G S P) ≫
      (SmoothNativeGroupoid.Realization.operations G S).target := by
  change (map (mixedFirst G S P) (mixedFirst_smooth G S P) ≫
    (actionDomainIso G S P).hom) ≫ SheafGroupoid.Bundle.anchor (SheafGroupoid.Bundle.ActionDomain P) = _
  rw [Category.assoc, ← mixedAnchor_equation]
  exact (model_isPullback (mixedAnchor_smooth G S P) S.target_etale).w

/-- Both arrows remain actual coordinates over the represented mixed domain. -/
def mixedComparison : object m (Mixed G S P) ⟶
    SheafGroupoid.Bundle.total (SheafGroupoid.Bundle.ActionDomain (SheafGroupoid.Bundle.ActionDomain P)) :=
  SheafGroupoid.Bundle.regularLift (SmoothNativeGroupoid.Realization.operations G S)
    (SheafGroupoid.Bundle.localObject (SheafGroupoid.Bundle.ActionDomain P))
    (map (mixedFirst G S P) (mixedFirst_smooth G S P) ≫ (actionDomainIso G S P).hom)
    (map (mixedLast G S P) (mixedLast_smooth G S P)) (mixed_compatible G S P)

def afterFirst (q : Mixed G S P) : ActionDomain G S P :=
  ⟨(action G S P q.val.1,q.val.2), (action_anchor G S P q.val.1).trans q.property⟩
theorem afterFirst_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (afterFirst G S P) :=
  modelLift_smooth (anchor_smooth G S P) S.target_etale _ _ _
    ((action_smooth G S P).comp (mixedFirst_smooth G S P)) (mixedLast_smooth G S P).continuous

theorem afterFirst_realization : map (afterFirst G S P) (afterFirst_smooth G S P) ≫
    (actionDomainIso G S P).hom = mixedComparison G S P ≫ SheafGroupoid.Bundle.afterFirst P := by
  apply (SheafGroupoid.Bundle.regular_isPullback
    (SmoothNativeGroupoid.Realization.operations G S) (SheafGroupoid.Bundle.localObject P)).hom_ext
  · rw [Category.assoc, SmoothGroupoidBundleRealization.actionDomainIso_projection, ← Category.assoc,
      ← map_comp]
    change map (action G S P ∘ mixedFirst G S P) _ ≫ _ = _
    rw [map_comp (mixedFirst G S P) (action G S P) (mixedFirst_smooth G S P) (action_smooth G S P),
      Category.assoc, SmoothGroupoidBundleRealization.action_realization]
    rfl
  · rw [Category.assoc, actionDomainIso_arrow, ← map_comp]
    rfl

def mixedArrows (q : Mixed G S P) : S.Composable := ⟨(q.val.2,q.val.1.val.2),q.property.symm⟩
theorem mixedArrows_smooth : ContMDiff (modelWithCorners m) (modelWithCorners n) ∞ (mixedArrows G S P) :=
  SmoothNativeGroupoid.Realization.lift_smooth G S _ _ (mixedLast_smooth G S P)
    ((model_second_smooth (anchor_smooth G S P) S.target_etale).comp (mixedFirst_smooth G S P)) _

def composeArrows (q : Mixed G S P) : ActionDomain G S P :=
  ⟨(q.val.1.val.1,G.composition (mixedArrows G S P q)),
    q.val.1.property.trans (Operations.Laws.comp_target (G := G) _ _ _).symm⟩
theorem composeArrows_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (composeArrows G S P) :=
  modelLift_smooth (anchor_smooth G S P) S.target_etale _ _ _
    ((sheets (anchor_smooth G S P) S.target_etale).smooth_proj.comp (mixedFirst_smooth G S P))
    (S.composition_smooth.comp (mixedArrows_smooth G S P)).continuous

theorem regularComposition_arrow {X : Sheaf SmoothOpenSite.topology Type}
    (a : X ⟶ SheafGroupoid.Bundle.total (SheafGroupoid.Bundle.ActionDomain P))
    (b : X ⟶ (SmoothNativeGroupoid.Realization.operations G S).arrows)
    (h : a ≫ (SheafGroupoid.Bundle.localObject (SheafGroupoid.Bundle.ActionDomain P)).map =
      b ≫ (SmoothNativeGroupoid.Realization.operations G S).target)
    (hc : b ≫ (SmoothNativeGroupoid.Realization.operations G S).target =
      (a ≫ SheafGroupoid.Bundle.regularArrowProjection
        (SmoothNativeGroupoid.Realization.operations G S) (SheafGroupoid.Bundle.localObject P)) ≫
          (SmoothNativeGroupoid.Realization.operations G S).source) :
    SheafGroupoid.Bundle.regularLift (SmoothNativeGroupoid.Realization.operations G S)
        (SheafGroupoid.Bundle.localObject (SheafGroupoid.Bundle.ActionDomain P)) a b h ≫
      SheafGroupoid.Bundle.composeArrows P ≫ SheafGroupoid.Bundle.regularArrowProjection
        (SmoothNativeGroupoid.Realization.operations G S) (SheafGroupoid.Bundle.localObject P) =
    CategoryTheory.Limits.pullback.lift b
      (a ≫ SheafGroupoid.Bundle.regularArrowProjection
        (SmoothNativeGroupoid.Realization.operations G S) (SheafGroupoid.Bundle.localObject P)) hc ≫
      (SmoothNativeGroupoid.Realization.operations G S).comp := by
  ext U x
  change SheafGroupoid.sectionEquiv (CategoryTheory.Limits.pullback.lift
    (SheafGroupoid.sectionEquiv.symm (b.hom.app U x))
    ((SheafGroupoid.sectionEquiv (U := U)).symm ((a.hom.app U x).2.val)) _ ≫
      (SmoothNativeGroupoid.Realization.operations G S).comp) = _
  generalize_proofs _ _ hpb
  have hb : SheafGroupoid.sectionEquiv.symm (b.hom.app U x) =
      (SheafGroupoid.sectionEquiv (U := U)).symm x ≫ b := by
    apply SheafGroupoid.sectionEquiv.injective
    simp only [SheafGroupoid.sectionEquiv_comp, Equiv.apply_symm_apply]
  have ha : (SheafGroupoid.sectionEquiv (U := U)).symm ((a.hom.app U x).2.val) =
      (SheafGroupoid.sectionEquiv (U := U)).symm x ≫
        (a ≫ SheafGroupoid.Bundle.regularArrowProjection
          (SmoothNativeGroupoid.Realization.operations G S) (SheafGroupoid.Bundle.localObject P)) := by
    apply SheafGroupoid.sectionEquiv.injective
    simp only [SheafGroupoid.sectionEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have hp : CategoryTheory.Limits.pullback.lift
      (SheafGroupoid.sectionEquiv.symm (b.hom.app U x))
      ((SheafGroupoid.sectionEquiv (U := U)).symm ((a.hom.app U x).2.val)) hpb =
      (SheafGroupoid.sectionEquiv (U := U)).symm x ≫ CategoryTheory.Limits.pullback.lift b
        (a ≫ SheafGroupoid.Bundle.regularArrowProjection
          (SmoothNativeGroupoid.Realization.operations G S) (SheafGroupoid.Bundle.localObject P)) hc := by
    apply CategoryTheory.Limits.pullback.hom_ext
    · simpa only [Category.assoc, CategoryTheory.Limits.pullback.lift_fst,
        CategoryTheory.Limits.pullback.lift_fst_assoc] using hb
    · simpa only [Category.assoc, CategoryTheory.Limits.pullback.lift_snd,
        CategoryTheory.Limits.pullback.lift_snd_assoc] using ha
  rw [hp, Category.assoc, SheafGroupoid.sectionEquiv_comp, Equiv.apply_symm_apply]
  rfl

theorem composeArrows_realization : map (composeArrows G S P) (composeArrows_smooth G S P) ≫
    (actionDomainIso G S P).hom = mixedComparison G S P ≫ SheafGroupoid.Bundle.composeArrows P := by
  apply (SheafGroupoid.Bundle.regular_isPullback
    (SmoothNativeGroupoid.Realization.operations G S) (SheafGroupoid.Bundle.localObject P)).hom_ext
  · rw [Category.assoc, SmoothGroupoidBundleRealization.actionDomainIso_projection, ← Category.assoc,
      ← map_comp]
    have hp := SheafGroupoid.Bundle.actionTotal_projection (SheafGroupoid.Bundle.ActionDomain P)
    rw [Category.assoc, hp, ← Category.assoc]
    dsimp only [mixedComparison]
    rw [SheafGroupoid.Bundle.regularLift_projection, Category.assoc,
      SmoothGroupoidBundleRealization.actionDomainIso_projection, ← Category.assoc, ← map_comp]
    rfl
  · rw [Category.assoc, actionDomainIso_arrow, ← map_comp, Category.assoc]
    let a := map (mixedFirst G S P) (mixedFirst_smooth G S P) ≫ (actionDomainIso G S P).hom
    let b := map (mixedLast G S P) (mixedLast_smooth G S P)
    let v : Mixed G S P → A := fun q => q.val.1.val.2
    have hv : ContMDiff (modelWithCorners m) (modelWithCorners n) ∞ v :=
      (model_second_smooth (anchor_smooth G S P) S.target_etale).comp (mixedFirst_smooth G S P)
    have hm : a ≫ SheafGroupoid.Bundle.regularArrowProjection
        (SmoothNativeGroupoid.Realization.operations G S) (SheafGroupoid.Bundle.localObject P) = map v hv := by
      dsimp only [a]
      rw [Category.assoc, actionDomainIso_arrow, ← map_comp]
      rfl
    have hc0 : b ≫ (SmoothNativeGroupoid.Realization.operations G S).target =
        map v hv ≫ (SmoothNativeGroupoid.Realization.operations G S).source := by
      change map (mixedLast G S P) _ ≫ map G.target _ = map v hv ≫ map G.source _
      rw [← map_comp, ← map_comp]
      congr 1
      exact funext (fun q => q.property.symm)
    have hc : b ≫ (SmoothNativeGroupoid.Realization.operations G S).target =
        (a ≫ SheafGroupoid.Bundle.regularArrowProjection
          (SmoothNativeGroupoid.Realization.operations G S) (SheafGroupoid.Bundle.localObject P)) ≫
            (SmoothNativeGroupoid.Realization.operations G S).source := by rw [hm]; exact hc0
    change _ = SheafGroupoid.Bundle.regularLift (SmoothNativeGroupoid.Realization.operations G S)
      (SheafGroupoid.Bundle.localObject (SheafGroupoid.Bundle.ActionDomain P))
      a b (mixed_compatible G S P) ≫ SheafGroupoid.Bundle.composeArrows P ≫ _
    rw [regularComposition_arrow G S P a b (mixed_compatible G S P) hc]
    have hp : CategoryTheory.Limits.pullback.lift b
        (a ≫ SheafGroupoid.Bundle.regularArrowProjection
          (SmoothNativeGroupoid.Realization.operations G S) (SheafGroupoid.Bundle.localObject P)) hc =
        CategoryTheory.Limits.pullback.lift b (map v hv) hc0 := by
      apply CategoryTheory.Limits.pullback.hom_ext <;> simp [hm]
    rw [hp]
    exact (SmoothNativeGroupoid.Realization.lift_composition G S (mixedLast G S P) v
      (mixedLast_smooth G S P) hv (fun q => q.property.symm)).symm

theorem action_assoc : action G S P ∘ composeArrows G S P = action G S P ∘ afterFirst G S P := by
  apply map_injective ((action_smooth G S P).comp (composeArrows_smooth G S P))
    ((action_smooth G S P).comp (afterFirst_smooth G S P))
  apply (cancel_mono (totalIso G S P).hom).mp
  rw [map_comp (composeArrows G S P) (action G S P) (composeArrows_smooth G S P) (action_smooth G S P),
    map_comp (afterFirst G S P) (action G S P) (afterFirst_smooth G S P) (action_smooth G S P)]
  simp only [Category.assoc, SmoothGroupoidBundleRealization.action_realization]
  rw [← Category.assoc, ← Category.assoc, composeArrows_realization, afterFirst_realization]
  exact (Category.assoc _ _ _).trans ((congrArg (fun t => mixedComparison G S P ≫ t)
    (SheafGroupoid.Bundle.actionTotal_assoc P)).trans (Category.assoc _ _ _).symm)

/-- Every split principal bundle determines native smooth operations on its derived total. -/
def principal : Principal (m := m) (B := B) (E := Total G S P) G S where
  projection := projection G S P
  projection_smooth := (projection_etale G S P).contMDiff
  anchor := anchor G S P
  anchor_smooth := anchor_smooth G S P
  act := action G S P
  act_smooth := action_smooth G S P
  invariant := action_invariant G S P
  act_anchor := action_anchor G S P
  act_unit := action_unit G S P
  act_comp e g h hgh hh := congrFun (action_assoc G S P) ⟨(⟨(e,h),hh⟩,g),hgh.symm⟩
  projection_etale := projection_etale G S P
  projection_surjective := SmoothGroupoidBundleRealization.projection_surjective
    (objectsIso G S) (arrowsIso G S) G.target S.target_etale (target_compat G S) P
  unique_arrows := unique_arrows G S P

/-- The recovered native object's split total is the original total at every stage. -/
def counitTotalIso : SheafGroupoid.Bundle.total (Principal.Realization.toPrincipal (principal G S P)) ≅
    SheafGroupoid.Bundle.total P :=
  SplitSheaf.displayIso (SheafGroupoid.Bundle.FromTotal.display
    (SmoothNativeGroupoid.Realization.operations G S)
    (map (projection G S P) (projection_etale G S P).contMDiff)
    (map (anchor G S P) (anchor_smooth G S P))) ≪≫ totalIso G S P

theorem totalIso_display : (totalIso G S P).hom ≫ SplitSheaf.p P.family =
    SheafGroupoid.Bundle.FromTotal.display (SmoothNativeGroupoid.Realization.operations G S)
      (map (projection G S P) (projection_etale G S P).contMDiff)
      (map (anchor G S P) (anchor_smooth G S P)) := by
  ext U x
  apply Prod.ext
  · exact congrArg (fun f => f.hom.app U x)
      (SmoothGroupoidBundleRealization.realizationIso_projection (objectsIso G S) (arrowsIso G S)
        G.target S.target_etale (target_compat G S) P)
  · exact congrArg (fun f => f.hom.app U x) (anchor_equation G S P).symm

theorem counitTotalIso_display : (counitTotalIso G S P).hom ≫ SplitSheaf.p P.family =
    SplitSheaf.p (Principal.Realization.toPrincipal (principal G S P)).family := by
  change (_ ≫ (totalIso G S P).hom) ≫ _ = _
  rw [Category.assoc, totalIso_display]
  exact SplitSheaf.displayIso_projection _

def counitFamily : (Principal.Realization.toPrincipal (principal G S P)).family.family ⟶ P.family.family :=
  SplitSheaf.mapOfTotal (counitTotalIso G S P).hom (counitTotalIso_display G S P)

theorem counitFamily_total : SplitSheaf.totalMap (counitFamily G S P) = (counitTotalIso G S P).hom :=
  SplitSheaf.totalMap_mapOfTotal _ _

section GeneralizedRecovery
variable {X : Sheaf SmoothOpenSite.topology Type}
  (e : X ⟶ object m (Total G S P)) (g : X ⟶ object n A)
  (he : e ≫ map (anchor G S P) (anchor_smooth G S P) =
    g ≫ (SmoothNativeGroupoid.Realization.operations G S).target)

include he in
theorem regular_compatible : (e ≫ (totalIso G S P).hom) ≫
    (SheafGroupoid.Bundle.localObject P).map = g ≫ (SmoothNativeGroupoid.Realization.operations G S).target := by
  change (e ≫ (totalIso G S P).hom) ≫ SheafGroupoid.Bundle.anchor P = _
  rw [Category.assoc, ← anchor_equation]
  exact he

theorem actionPair_realization : Realization.actionPair (principal G S P).toRightAction e g he ≫
    (actionDomainIso G S P).hom = SheafGroupoid.Bundle.regularLift
      (SmoothNativeGroupoid.Realization.operations G S) (SheafGroupoid.Bundle.localObject P)
      (e ≫ (totalIso G S P).hom) g (regular_compatible G S P e g he) := by
  apply (SheafGroupoid.Bundle.regular_isPullback
    (SmoothNativeGroupoid.Realization.operations G S) (SheafGroupoid.Bundle.localObject P)).hom_ext
  · rw [Category.assoc, SmoothGroupoidBundleRealization.actionDomainIso_projection,
      ← Category.assoc, SheafGroupoid.Bundle.regularLift_projection]
    exact congrArg (fun t => t ≫ (totalIso G S P).hom)
      (Realization.actionPair_first (principal G S P).toRightAction e g he)
  · rw [Category.assoc, actionDomainIso_arrow, SheafGroupoid.Bundle.regularLift_arrow]
    exact Realization.actionPair_second (principal G S P).toRightAction e g he

theorem actionMap_realization : Realization.actionMap (principal G S P).toRightAction e g he ≫
    (totalIso G S P).hom = SheafGroupoid.Bundle.regularLift
      (SmoothNativeGroupoid.Realization.operations G S) (SheafGroupoid.Bundle.localObject P)
      (e ≫ (totalIso G S P).hom) g (regular_compatible G S P e g he) ≫
        SheafGroupoid.Bundle.actionTotal P := by
  change (Realization.actionPair (principal G S P).toRightAction e g he ≫
    map (action G S P) (action_smooth G S P)) ≫ _ = _
  rw [Category.assoc, SmoothGroupoidBundleRealization.action_realization,
    ← Category.assoc, actionPair_realization]
  rfl
end GeneralizedRecovery

theorem counitFamily_actionTotal :
    SheafGroupoid.Bundle.actionTotal (Principal.Realization.toPrincipal (principal G S P)) ≫
      SplitSheaf.totalMap (counitFamily G S P) =
    SheafGroupoid.Bundle.familyActionDomainMap (counitFamily G S P) ≫ SheafGroupoid.Bundle.actionTotal P := by
  let N := principal G S P
  let Q := Principal.Realization.toPrincipal N
  let R := Realization.totalAction N.toRightAction
  let d := SplitSheaf.displayIso (SheafGroupoid.Bundle.FromTotal.display
    (SmoothNativeGroupoid.Realization.operations G S)
    (Realization.projection N.toRightAction) (Realization.anchor N.toRightAction))
  let e := SheafGroupoid.Bundle.projection (SheafGroupoid.Bundle.ActionDomain Q) ≫ d.hom
  let a := SheafGroupoid.Bundle.regularArrowProjection
    (SmoothNativeGroupoid.Realization.operations G S) (SheafGroupoid.Bundle.localObject Q)
  have hd : d.hom ≫ Realization.anchor N.toRightAction = SheafGroupoid.Bundle.anchor Q := by
    change d.hom ≫ Realization.anchor N.toRightAction =
      SplitSheaf.p Q.family ≫ SheafRelation.snd (object m B) (object n O)
    exact (congrArg (fun f => f ≫ SheafRelation.snd (object m B)
      (SmoothNativeGroupoid.Realization.operations G S).objects)
      (SplitSheaf.displayIso_projection (SheafGroupoid.Bundle.FromTotal.display
        (SmoothNativeGroupoid.Realization.operations G S)
        (Realization.projection N.toRightAction) (Realization.anchor N.toRightAction))))
  have he : e ≫ Realization.anchor N.toRightAction =
      a ≫ (SmoothNativeGroupoid.Realization.operations G S).target := by
    dsimp only [e]
    rw [Category.assoc, hd]
    exact SheafGroupoid.Bundle.regular_square _ (SheafGroupoid.Bundle.localObject Q)
  let g : (SmoothNativeGroupoid.Realization.operations G S).Arrow
      ⟨a ≫ (SmoothNativeGroupoid.Realization.operations G S).source⟩
      ⟨e ≫ Realization.anchor N.toRightAction⟩ := ⟨a,rfl,he.symm⟩
  have hi : R.actionInput (Principal.Realization.unique_transport N)
      (Principal.Realization.projection_isLocallySurjective N) e g rfl = 𝟙 _ := by
    apply (SheafGroupoid.Bundle.regular_isPullback
      (SmoothNativeGroupoid.Realization.operations G S) (SheafGroupoid.Bundle.localObject Q)).hom_ext
    · refine (SheafGroupoid.Bundle.regularLift_projection _ _ _ _ _).trans ?_
      change e ≫ d.inv = 𝟙 _ ≫ SheafGroupoid.Bundle.projection (SheafGroupoid.Bundle.ActionDomain Q)
      dsimp only [e]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    · exact (SheafGroupoid.Bundle.regularLift_arrow _ _ _ _ _).trans (Category.id_comp a).symm
  have hl := R.actionInput_total (Principal.Realization.unique_transport N)
    (Principal.Realization.projection_isLocallySurjective N) e g rfl
  rw [hi, Category.id_comp] at hl
  change SheafGroupoid.Bundle.actionTotal Q ≫ d.hom = Realization.actionMap N.toRightAction e a he at hl
  have hp : SheafGroupoid.Bundle.regularLift
      (SmoothNativeGroupoid.Realization.operations G S) (SheafGroupoid.Bundle.localObject P)
      (e ≫ (totalIso G S P).hom) a (regular_compatible G S P e a he) =
      SheafGroupoid.Bundle.familyActionDomainMap (counitFamily G S P) := by
    apply (SheafGroupoid.Bundle.regular_isPullback
      (SmoothNativeGroupoid.Realization.operations G S) (SheafGroupoid.Bundle.localObject P)).hom_ext
    · rw [SheafGroupoid.Bundle.regularLift_projection]
      change e ≫ (totalIso G S P).hom =
        SheafGroupoid.Bundle.projection (SheafGroupoid.Bundle.ActionDomain Q) ≫
          SplitSheaf.totalMap (counitFamily G S P)
      rw [counitFamily_total]
      rfl
    · rw [SheafGroupoid.Bundle.regularLift_arrow]
      rfl
  rw [counitFamily_total]
  change SheafGroupoid.Bundle.actionTotal Q ≫ (d.hom ≫ (totalIso G S P).hom) = _
  rw [← Category.assoc, hl]
  change Realization.actionMap N.toRightAction e a he ≫ (totalIso G S P).hom = _
  rw [actionMap_realization, hp]

/-- The total realization comparison respects the original action, not only its indices. -/
def counitMap : SheafGroupoid.Bundle.Map (Principal.Realization.toPrincipal (principal G S P)) P where
  hom := counitFamily G S P
  equivariant := SheafGroupoid.Bundle.equivariant_of_actionTotal _ (counitFamily_actionTotal G S P)

/-- Structured recovery on the full original split principal bundle. -/
def counitIso : Principal.Realization.toPrincipal (principal G S P) ≅ P := asIso (counitMap G S P)

section RecoveryMaps
variable {P} {Q T : SheafGroupoid.Bundle.Principal (SmoothNativeGroupoid.Realization.operations G S) (object m B)}

/-- Recover every bundle map by the proved full Hom comparison and structured counit. -/
def recoverMap (k : SheafGroupoid.Bundle.Map P Q) : Map (principal G S P) (principal G S Q) :=
  Map.Realization.fromSheafMap ((counitIso G S P).hom ≫ k ≫ (counitIso G S Q).inv)

@[simp] theorem recoverMap_realization (k : SheafGroupoid.Bundle.Map P Q) :
    Map.Realization.toSheafMap (recoverMap G S k) =
      (counitIso G S P).hom ≫ k ≫ (counitIso G S Q).inv :=
  Map.Realization.toSheafMap_fromSheafMap _

theorem counit_natural (k : SheafGroupoid.Bundle.Map P Q) :
    Map.Realization.toSheafMap (recoverMap G S k) ≫ (counitIso G S Q).hom =
      (counitIso G S P).hom ≫ k := by
  rw [recoverMap_realization]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[simp] theorem recoverMap_ident : recoverMap G S (𝟙 P) = Map.ident (principal G S P) := by
  apply (Map.Realization.homEquiv (P := principal G S P) (Q := principal G S P)).injective
  change Map.Realization.toSheafMap _ = Map.Realization.toSheafMap _
  rw [recoverMap_realization, Map.Realization.toSheafMap_ident]
  simp
  rfl

@[simp] theorem recoverMap_comp (k : SheafGroupoid.Bundle.Map P Q) (l : SheafGroupoid.Bundle.Map Q T) :
    recoverMap G S (k.comp l) = (recoverMap G S k).comp (recoverMap G S l) := by
  apply (Map.Realization.homEquiv (P := principal G S P) (Q := principal G S T)).injective
  change Map.Realization.toSheafMap _ = Map.Realization.toSheafMap _
  rw [Map.Realization.toSheafMap_comp, recoverMap_realization, recoverMap_realization, recoverMap_realization]
  change (counitIso G S P).hom ≫ ((k : P ⟶ Q) ≫ (l : Q ⟶ T)) ≫ (counitIso G S T).inv =
    ((counitIso G S P).hom ≫ k ≫ (counitIso G S Q).inv) ≫
    ((counitIso G S Q).hom ≫ l ≫ (counitIso G S T).inv)
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
end RecoveryMaps

end SquareKit.SmoothNativePrincipalBundle.Recovery
