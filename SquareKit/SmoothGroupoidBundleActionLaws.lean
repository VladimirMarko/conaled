import SquareKit.SmoothGroupoidBundleGeometry

/-! Native action unit and composition laws transported from the original bundle. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothGroupoidBundleRealization
open CategoryTheory ManifoldRealization SheafGroupoid SmoothEtalePullback
open scoped Manifold ContDiff
variable {m n : ℕ} {M A O : Type}
  [TopologicalSpace M] [ChartedSpace (Space m) M] [IsManifold (modelWithCorners m) ∞ M]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  {H : SheafGroupoid.Operations SmoothOpenSite.topology} [H.Laws]
  (objects : object n O ≅ H.objects) (arrows : object n A ≅ H.arrows)
  (target : A → O) (ht : IsLocalDiffeomorph (modelWithCorners n) (modelWithCorners n) ∞ target)
  (ht_eq : ManifoldRealization.map target ht.contMDiff ≫ objects.hom = arrows.hom ≫ H.target)
  (P : Bundle.Principal H (object m M))


theorem actionSheaf_anchor : actionSheaf P ≫ Bundle.anchor P =
    Bundle.regularArrowProjection H (Bundle.localObject P) ≫ H.source := by
  ext V z
  exact (congrArg Prod.fst z.2.property).symm

theorem actionSheaf_unit : Bundle.regularIdentitySection H (Bundle.localObject P) ≫ actionSheaf P =
    𝟙 (Bundle.total P) := by
  ext V z
  rcases z with ⟨⟨x,b⟩,p⟩
  change (⟨(x,b), P.act ((object m M).obj.elementsMk V x)
    (Bundle.regularFiberEquiv H (Bundle.localObject P)
      ((Bundle.total P).obj.elementsMk V ⟨(x,b),p⟩) ⟨b⟩
      (Bundle.regularIdentity H (Bundle.localObject P) ((Bundle.total P).obj.elementsMk V ⟨(x,b),p⟩))) p⟩ :
        (Bundle.total P).obj.obj V) = ⟨(x,b),p⟩
  have hi : Bundle.regularFiberEquiv H (Bundle.localObject P)
      ((Bundle.total P).obj.elementsMk V ⟨(x,b),p⟩) ⟨b⟩
      (Bundle.regularIdentity H (Bundle.localObject P) ((Bundle.total P).obj.elementsMk V ⟨(x,b),p⟩)) =
        𝟙 (⟨b⟩ : H.Section V) :=
    Bundle.regularFiberEquiv_identity H (Bundle.localObject P) ((Bundle.total P).obj.elementsMk V ⟨(x,b),p⟩)
  rw [hi, P.act_id]

def unitInsertion : Total objects arrows target ht ht_eq P → ActionDomain objects arrows target ht ht_eq P :=
  reconstruct ((realizationIso objects arrows target ht ht_eq P).hom ≫
    Bundle.regularIdentitySection H (Bundle.localObject P) ≫ (actionDomainIso objects arrows target ht ht_eq P).inv)

theorem unitInsertion_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞
    (unitInsertion objects arrows target ht ht_eq P) := reconstruct_smooth _

theorem unitInsertion_realization :
    map (unitInsertion objects arrows target ht ht_eq P) (unitInsertion_smooth objects arrows target ht ht_eq P) ≫
      (actionDomainIso objects arrows target ht ht_eq P).hom =
    (realizationIso objects arrows target ht ht_eq P).hom ≫ Bundle.regularIdentitySection H (Bundle.localObject P) := by
  change map (reconstruct _) (reconstruct_smooth _) ≫ _ = _
  rw [map_reconstruct]
  simp

theorem action_unit : action objects arrows target ht ht_eq P ∘ unitInsertion objects arrows target ht ht_eq P = id := by
  apply map_injective ((action_smooth objects arrows target ht ht_eq P).comp
    (unitInsertion_smooth objects arrows target ht ht_eq P)) contMDiff_id
  apply (cancel_mono (realizationIso objects arrows target ht ht_eq P).hom).mp
  rw [map_comp (unitInsertion objects arrows target ht ht_eq P) (action objects arrows target ht ht_eq P)
    (unitInsertion_smooth objects arrows target ht ht_eq P) (action_smooth objects arrows target ht ht_eq P),
    map_id, Category.assoc, action_realization, ← Category.assoc,
    unitInsertion_realization, Category.assoc, actionSheaf_unit, Category.comp_id, Category.id_comp]

/-- Two consecutive arrows form an actual second anchor–target pullback. -/
abbrev IteratedActionDomain := Model
  (nativeObject_smooth objects (actionDomainIso objects arrows target ht ht_eq P)
    (Bundle.localObject (Bundle.ActionDomain P))) ht

def iteratedActionDomainIso : object m (IteratedActionDomain objects arrows target ht ht_eq P) ≅
    Bundle.total (Bundle.ActionDomain (Bundle.ActionDomain P)) :=
  derivedRegularModelIso objects arrows (actionDomainIso objects arrows target ht ht_eq P)
    (Bundle.localObject (Bundle.ActionDomain P)) target ht ht_eq

def composeInsertion : IteratedActionDomain objects arrows target ht ht_eq P →
    ActionDomain objects arrows target ht ht_eq P :=
  reconstruct ((iteratedActionDomainIso objects arrows target ht ht_eq P).hom ≫ Bundle.composeArrows P ≫
    (actionDomainIso objects arrows target ht ht_eq P).inv)

def afterFirstInsertion : IteratedActionDomain objects arrows target ht ht_eq P →
    ActionDomain objects arrows target ht ht_eq P :=
  reconstruct ((iteratedActionDomainIso objects arrows target ht ht_eq P).hom ≫ Bundle.afterFirst P ≫
    (actionDomainIso objects arrows target ht ht_eq P).inv)

theorem composeInsertion_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞
    (composeInsertion objects arrows target ht ht_eq P) := reconstruct_smooth _

theorem afterFirstInsertion_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞
    (afterFirstInsertion objects arrows target ht ht_eq P) := reconstruct_smooth _

theorem composeInsertion_realization :
    map (composeInsertion objects arrows target ht ht_eq P) (composeInsertion_smooth objects arrows target ht ht_eq P) ≫
      (actionDomainIso objects arrows target ht ht_eq P).hom =
    (iteratedActionDomainIso objects arrows target ht ht_eq P).hom ≫ Bundle.composeArrows P := by
  change map (reconstruct _) (reconstruct_smooth _) ≫ _ = _
  rw [map_reconstruct]
  simp

theorem afterFirstInsertion_realization :
    map (afterFirstInsertion objects arrows target ht ht_eq P) (afterFirstInsertion_smooth objects arrows target ht ht_eq P) ≫
      (actionDomainIso objects arrows target ht ht_eq P).hom =
    (iteratedActionDomainIso objects arrows target ht ht_eq P).hom ≫ Bundle.afterFirst P := by
  change map (reconstruct _) (reconstruct_smooth _) ≫ _ = _
  rw [map_reconstruct]
  simp

/-- Acting after composing the actual arrows equals the two successive actions. -/
theorem action_assoc :
    action objects arrows target ht ht_eq P ∘ composeInsertion objects arrows target ht ht_eq P =
      action objects arrows target ht ht_eq P ∘ afterFirstInsertion objects arrows target ht ht_eq P := by
  apply map_injective ((action_smooth objects arrows target ht ht_eq P).comp
    (composeInsertion_smooth objects arrows target ht ht_eq P))
    ((action_smooth objects arrows target ht ht_eq P).comp (afterFirstInsertion_smooth objects arrows target ht ht_eq P))
  apply (cancel_mono (realizationIso objects arrows target ht ht_eq P).hom).mp
  rw [map_comp (composeInsertion objects arrows target ht ht_eq P) (action objects arrows target ht ht_eq P)
      (composeInsertion_smooth objects arrows target ht ht_eq P) (action_smooth objects arrows target ht ht_eq P),
    map_comp (afterFirstInsertion objects arrows target ht ht_eq P) (action objects arrows target ht ht_eq P)
      (afterFirstInsertion_smooth objects arrows target ht ht_eq P) (action_smooth objects arrows target ht ht_eq P)]
  simp only [Category.assoc, action_realization]
  rw [← Category.assoc, ← Category.assoc, composeInsertion_realization, afterFirstInsertion_realization]
  exact Category.assoc _ _ _ |>.trans ((congrArg (fun t =>
    (iteratedActionDomainIso objects arrows target ht ht_eq P).hom ≫ t) (Bundle.actionTotal_assoc P)).trans
      (Category.assoc _ _ _).symm)

end SquareKit.SmoothGroupoidBundleRealization
