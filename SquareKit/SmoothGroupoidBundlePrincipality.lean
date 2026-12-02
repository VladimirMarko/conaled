import SquareKit.SmoothGroupoidBundleActionLaws
import SquareKit.SheafGroupoidBundleDivision

/-! The actual action pairing is a diffeomorphism, yielding smooth division. -/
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


abbrev actionFirst : ActionDomain objects arrows target ht ht_eq P → Total objects arrows target ht ht_eq P :=
  fun z => z.val.1

theorem actionFirst_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞
    (actionFirst objects arrows target ht ht_eq P) :=
  (sheets (anchor_smooth objects arrows target ht ht_eq P) ht).smooth_proj

theorem actionDomainIso_projection :
    (actionDomainIso objects arrows target ht ht_eq P).hom ≫ Bundle.projection (Bundle.ActionDomain P) =
    map (actionFirst objects arrows target ht ht_eq P) (actionFirst_smooth objects arrows target ht ht_eq P) ≫
      (realizationIso objects arrows target ht ht_eq P).hom :=
  regularModelIso_projection objects arrows (realizationIso objects arrows target ht ht_eq P)
    (Bundle.localObject P) (anchor objects arrows target ht ht_eq P)
    (anchor_smooth objects arrows target ht ht_eq P) target ht
    (realizationIso_anchor objects arrows target ht ht_eq P) ht_eq

/-- The ordinary action and first projection form an all-stage cartesian square. -/
theorem action_isPullback : IsPullback
    (map (action objects arrows target ht ht_eq P) (action_smooth objects arrows target ht ht_eq P))
    (map (actionFirst objects arrows target ht ht_eq P) (actionFirst_smooth objects arrows target ht ht_eq P))
    (map (projection objects arrows target ht ht_eq P) (projection_etale objects arrows target ht ht_eq P).contMDiff)
    (map (projection objects arrows target ht ht_eq P) (projection_etale objects arrows target ht ht_eq P).contMDiff) := by
  refine (Bundle.actionTotal_isPullback P).of_iso'
    (actionDomainIso objects arrows target ht ht_eq P)
    (realizationIso objects arrows target ht ht_eq P)
    (realizationIso objects arrows target ht ht_eq P) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (action_realization objects arrows target ht ht_eq P).symm
  · exact actionDomainIso_projection objects arrows target ht ht_eq P
  · simpa only [Iso.refl_hom, Category.comp_id] using realizationIso_projection objects arrows target ht ht_eq P
  · simpa only [Iso.refl_hom, Category.comp_id] using realizationIso_projection objects arrows target ht ht_eq P

/-- The ordinary equality subtype with its induced base-dimensional smooth structure. -/
abbrev EqualBase := Model (projection_etale objects arrows target ht ht_eq P).contMDiff
  (projection_etale objects arrows target ht ht_eq P)

abbrev equalBaseFirst : EqualBase objects arrows target ht ht_eq P → Total objects arrows target ht ht_eq P := fun z => z.val.1
abbrev equalBaseSecond : EqualBase objects arrows target ht ht_eq P → Total objects arrows target ht ht_eq P := fun z => z.val.2

theorem equalBaseFirst_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞
    (equalBaseFirst objects arrows target ht ht_eq P) :=
  (sheets (projection_etale objects arrows target ht ht_eq P).contMDiff
    (projection_etale objects arrows target ht ht_eq P)).smooth_proj

theorem equalBaseSecond_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞
    (equalBaseSecond objects arrows target ht ht_eq P) :=
  model_second_smooth _ _

/-- Geometric principality: the action domain is smoothly isomorphic to equal-base pairs. -/
def actionPairing : Diffeomorph (modelWithCorners m) (modelWithCorners m)
    (ActionDomain objects arrows target ht ht_eq P) (EqualBase objects arrows target ht ht_eq P) ∞ :=
  pullbackDiffeomorph (action_isPullback objects arrows target ht ht_eq P)
    (model_isPullback (projection_etale objects arrows target ht ht_eq P).contMDiff
      (projection_etale objects arrows target ht ht_eq P))

theorem actionPairing_first :
    equalBaseFirst objects arrows target ht ht_eq P ∘ actionPairing objects arrows target ht ht_eq P =
      action objects arrows target ht ht_eq P := by
  apply map_injective ((equalBaseFirst_smooth objects arrows target ht ht_eq P).comp
    (actionPairing objects arrows target ht ht_eq P).contMDiff_toFun) (action_smooth objects arrows target ht ht_eq P)
  exact (map_comp (actionPairing objects arrows target ht ht_eq P)
    (equalBaseFirst objects arrows target ht ht_eq P)
    (actionPairing objects arrows target ht ht_eq P).contMDiff_toFun
    (equalBaseFirst_smooth objects arrows target ht ht_eq P)).trans (pullbackDiffeomorph_first _ _)

theorem actionPairing_second :
    equalBaseSecond objects arrows target ht ht_eq P ∘ actionPairing objects arrows target ht ht_eq P =
      actionFirst objects arrows target ht ht_eq P := by
  apply map_injective ((equalBaseSecond_smooth objects arrows target ht ht_eq P).comp
    (actionPairing objects arrows target ht ht_eq P).contMDiff_toFun) (actionFirst_smooth objects arrows target ht ht_eq P)
  exact (map_comp (actionPairing objects arrows target ht ht_eq P)
    (equalBaseSecond objects arrows target ht ht_eq P)
    (actionPairing objects arrows target ht ht_eq P).contMDiff_toFun
    (equalBaseSecond_smooth objects arrows target ht ht_eq P)).trans (pullbackDiffeomorph_second _ _)

/-- The diffeomorphism is the ordinary action pairing, with no change of coordinates hidden. -/
theorem actionPairing_apply (q : ActionDomain objects arrows target ht ht_eq P) :
    (actionPairing objects arrows target ht ht_eq P q).val =
      (action objects arrows target ht ht_eq P q, q.val.1) :=
  Prod.ext (congrFun (actionPairing_first objects arrows target ht ht_eq P) q)
    (congrFun (actionPairing_second objects arrows target ht ht_eq P) q)

abbrev divisionLift : EqualBase objects arrows target ht ht_eq P → ActionDomain objects arrows target ht ht_eq P :=
  (actionPairing objects arrows target ht ht_eq P).symm

/-- Division returns an actual groupoid arrow, smoothly in the pair of points. -/
def division : EqualBase objects arrows target ht ht_eq P → A :=
  fun z => (divisionLift objects arrows target ht ht_eq P z).val.2

theorem division_smooth : ContMDiff (modelWithCorners m) (modelWithCorners n) ∞
    (division objects arrows target ht ht_eq P) :=
  (model_second_smooth (anchor_smooth objects arrows target ht ht_eq P) ht).comp
    (actionPairing objects arrows target ht ht_eq P).contMDiff_invFun

theorem divisionLift_first (z : EqualBase objects arrows target ht ht_eq P) :
    (divisionLift objects arrows target ht ht_eq P z).val.1 = z.val.2 := by
  have h := congrFun (actionPairing_second objects arrows target ht ht_eq P)
    (divisionLift objects arrows target ht ht_eq P z)
  exact h.symm.trans (congrArg (fun w : EqualBase objects arrows target ht ht_eq P => w.val.2)
    ((actionPairing objects arrows target ht ht_eq P).toEquiv.apply_symm_apply z))

theorem division_target (z : EqualBase objects arrows target ht ht_eq P) :
    target (division objects arrows target ht ht_eq P z) =
      anchor objects arrows target ht ht_eq P z.val.2 := by
  exact (divisionLift objects arrows target ht ht_eq P z).property.symm.trans
    (congrArg (anchor objects arrows target ht ht_eq P) (divisionLift_first objects arrows target ht ht_eq P z))

/-- Acting by the recovered arrow takes the second point to the first point. -/
theorem division_spec (z : EqualBase objects arrows target ht ht_eq P) :
    action objects arrows target ht ht_eq P (divisionLift objects arrows target ht ht_eq P z) = z.val.1 := by
  have h := congrFun (actionPairing_first objects arrows target ht ht_eq P)
    (divisionLift objects arrows target ht ht_eq P z)
  exact h.symm.trans (congrArg (fun w : EqualBase objects arrows target ht ht_eq P => w.val.1)
    ((actionPairing objects arrows target ht ht_eq P).toEquiv.apply_symm_apply z))

/-- Division after the actual action pairing recovers the original arrow. -/
theorem division_action (q : ActionDomain objects arrows target ht ht_eq P) :
    division objects arrows target ht ht_eq P (actionPairing objects arrows target ht ht_eq P q) = q.val.2 :=
  congrArg (fun w : ActionDomain objects arrows target ht ht_eq P => w.val.2)
    ((actionPairing objects arrows target ht ht_eq P).toEquiv.symm_apply_apply q)

/-- The smooth division arrow is the unique arrow carrying the specified point to its partner. -/
theorem division_unique (z : EqualBase objects arrows target ht ht_eq P)
    (q : ActionDomain objects arrows target ht ht_eq P)
    (hq : q.val.1 = z.val.2) (ha : action objects arrows target ht ht_eq P q = z.val.1) :
    q.val.2 = division objects arrows target ht ht_eq P z := by
  have he : actionPairing objects arrows target ht ht_eq P q = z := by
    apply Subtype.ext
    exact (actionPairing_apply objects arrows target ht ht_eq P q).trans (Prod.ext ha hq)
  exact (division_action objects arrows target ht ht_eq P q).symm.trans
    (congrArg (division objects arrows target ht ht_eq P) he)

end SquareKit.SmoothGroupoidBundleRealization
