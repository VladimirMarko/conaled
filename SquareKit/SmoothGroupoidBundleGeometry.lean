import SquareKit.SmoothGroupoidBundleRealization
import SquareKit.SheafGroupoidBundleActionTotal

/-! Native projection, anchor, and action recovered with their all-stage equations. -/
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

abbrev projection : Total objects arrows target ht ht_eq P → M :=
  SmoothEtaleDescentGluing.projection (Opens P) (LocalModel objects target ht P)
    (localProjection objects target ht P) (localProjection_etale objects target ht P)
    (Bundle.projection P) (localTotal objects arrows target ht ht_eq P)
    (localSquare objects arrows target ht ht_eq P)

theorem projection_etale : IsLocalDiffeomorph (modelWithCorners m) (modelWithCorners m) ∞
    (projection objects arrows target ht ht_eq P) :=
  SmoothEtaleDescentGluing.projection_etale (Opens P) (LocalModel objects target ht P)
    (localProjection objects target ht P) (localProjection_etale objects target ht P)
    (Bundle.projection P) (localTotal objects arrows target ht ht_eq P)
    (localSquare objects arrows target ht ht_eq P)

theorem realizationIso_projection :
    (realizationIso objects arrows target ht ht_eq P).hom ≫ Bundle.projection P =
      map (projection objects arrows target ht ht_eq P) (projection_etale objects arrows target ht ht_eq P).contMDiff :=
  SmoothEtaleDescentGluing.comparison_projection (Opens P) (LocalModel objects target ht P)
    (localProjection objects target ht P) (localProjection_etale objects target ht P)
    (Bundle.projection P) (localTotal objects arrows target ht ht_eq P)
    (localSquare objects arrows target ht ht_eq P)

include ht_eq in
theorem localProjection_surjective (i : (refined P).Index) :
    Function.Surjective (localProjection objects target ht P i) := by
  intro x
  obtain ⟨g,hg⟩ := target_surjective objects arrows target ht ht_eq
    (nativeObject objects (sourceBaseIso P i) (localObject P i) x)
  exact ⟨⟨(x,g),hg.symm⟩,rfl⟩

/-- The constructed projection is a genuine surjective étale cover. -/
theorem projection_surjective : Function.Surjective (projection objects arrows target ht ht_eq P) := by
  intro x
  obtain ⟨i,hi⟩ := covers P x
  obtain ⟨e,he⟩ := localProjection_surjective objects arrows target ht ht_eq P i ⟨x,hi⟩
  refine ⟨SmoothEtaleDescentGluing.inclusion (Opens P) (LocalModel objects target ht P)
    (localProjection objects target ht P) (localProjection_etale objects target ht P)
    (Bundle.projection P) (localTotal objects arrows target ht ht_eq P)
    (localSquare objects arrows target ht ht_eq P) i e, ?_⟩
  have h := congrFun (SmoothEtaleDescentGluing.inclusion_projection (Opens P) (LocalModel objects target ht P)
    (localProjection objects target ht P) (localProjection_etale objects target ht P)
    (Bundle.projection P) (localTotal objects arrows target ht ht_eq P)
    (localSquare objects arrows target ht ht_eq P) i) e
  exact h.trans (congrArg Subtype.val he)

abbrev anchor : Total objects arrows target ht ht_eq P → O :=
  nativeObject objects (realizationIso objects arrows target ht ht_eq P) (Bundle.localObject P)

theorem anchor_smooth : ContMDiff (modelWithCorners m) (modelWithCorners n) ∞
    (anchor objects arrows target ht ht_eq P) :=
  nativeObject_smooth objects (realizationIso objects arrows target ht ht_eq P) (Bundle.localObject P)

theorem realizationIso_anchor :
    map (anchor objects arrows target ht ht_eq P) (anchor_smooth objects arrows target ht ht_eq P) ≫ objects.hom =
      (realizationIso objects arrows target ht ht_eq P).hom ≫ Bundle.anchor P :=
  nativeObject_equation objects (realizationIso objects arrows target ht ht_eq P) (Bundle.localObject P)

/-- The action domain is the actual pullback of the anchor and target. -/
abbrev ActionDomain := Model (anchor_smooth objects arrows target ht ht_eq P) ht

def actionDomainIso : object m (ActionDomain objects arrows target ht ht_eq P) ≅
    Bundle.total (Bundle.regular H (Bundle.localObject P)) :=
  derivedRegularModelIso objects arrows (realizationIso objects arrows target ht ht_eq P)
    (Bundle.localObject P) target ht ht_eq

/-- The canonical regular-bundle map evaluates the original action on its point. -/
def actionSheaf : Bundle.total (Bundle.regular H (Bundle.localObject P)) ⟶ Bundle.total P :=
  Bundle.actionTotal P

def action : ActionDomain objects arrows target ht ht_eq P → Total objects arrows target ht ht_eq P :=
  reconstruct ((actionDomainIso objects arrows target ht ht_eq P).hom ≫ actionSheaf P ≫
    (realizationIso objects arrows target ht ht_eq P).inv)

theorem action_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞
    (action objects arrows target ht ht_eq P) := reconstruct_smooth _

/-- The recovered smooth action is the original action at every presentation stage. -/
theorem action_realization :
    map (action objects arrows target ht ht_eq P) (action_smooth objects arrows target ht ht_eq P) ≫
      (realizationIso objects arrows target ht ht_eq P).hom =
      (actionDomainIso objects arrows target ht ht_eq P).hom ≫ actionSheaf P := by
  change map (reconstruct _) (reconstruct_smooth _) ≫ _ = _
  rw [map_reconstruct]
  simp

theorem actionSheaf_projection : actionSheaf P ≫ Bundle.projection P =
    Bundle.projection (Bundle.regular H (Bundle.localObject P)) ≫ Bundle.projection P := by
  exact Bundle.actionTotal_projection P

end SquareKit.SmoothGroupoidBundleRealization
