import SquareKit.SmoothNativePrincipalBundle
import SquareKit.SmoothNativeGroupoidRealization
import SquareKit.SheafGroupoidBundleFromTotal

/-! Native right actions on actual pullbacks, realized over arbitrary sheaf parameters. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothNativePrincipalBundle.Realization
open CategoryTheory CategoryTheory.Limits ManifoldRealization SmoothEtalePullback SmoothNativeGroupoid
open scoped Manifold ContDiff
variable {m n : ℕ} {O A B E : Type}
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace E] [ChartedSpace (Space m) E] [IsManifold (modelWithCorners m) ∞ E]
  {G : Operations O A} [G.Laws] {S : G.Geometry (n := n)}
  (P : RightAction (m := m) (B := B) (E := E) G S)

abbrev ActionDomain := Model P.anchor_smooth S.target_etale
abbrev projection := map P.projection P.projection_smooth
abbrev anchor := map P.anchor P.anchor_smooth
abbrev first := map (n := m) (m := m) (fun q : ActionDomain P => q.val.1)
  (sheets P.anchor_smooth S.target_etale).smooth_proj
abbrev second := map (fun q : ActionDomain P => q.val.2) (model_second_smooth P.anchor_smooth S.target_etale)
abbrev square := model_isPullback P.anchor_smooth S.target_etale
abbrev act := map P.act P.act_smooth

omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem act_projection : act P ≫ projection P = first P ≫ projection P := by
  rw [act, projection, first, ← map_comp, ← map_comp]
  congr 1
  exact funext P.invariant

omit [IsManifold (modelWithCorners m) ∞ B] in
theorem act_anchor : act P ≫ anchor P = second P ≫ SmoothNativeGroupoid.Realization.source G S := by
  rw [act, anchor, second, SmoothNativeGroupoid.Realization.source, ← map_comp, ← map_comp]
  congr 1
  exact funext P.act_anchor

abbrev mixedAnchor : ActionDomain P → O := fun q => G.source q.val.2
abbrev mixedAnchor_smooth := S.source_etale.contMDiff.comp (model_second_smooth P.anchor_smooth S.target_etale)
abbrev Mixed := Model (mixedAnchor_smooth P) S.target_etale
abbrev mixedFirst : Mixed P → ActionDomain P := fun q => q.val.1
abbrev mixedLast : Mixed P → A := fun q => q.val.2
omit [IsManifold (modelWithCorners m) ∞ B] in
theorem mixedFirst_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (mixedFirst P) :=
  (sheets (mixedAnchor_smooth P) S.target_etale).smooth_proj
abbrev mixedLast_smooth := model_second_smooth (mixedAnchor_smooth P) S.target_etale
abbrev mixedSquare := model_isPullback (mixedAnchor_smooth P) S.target_etale
abbrev mixedPoint : Mixed P → E := fun q => q.val.1.val.1
abbrev mixedMiddle : Mixed P → A := fun q => q.val.1.val.2
abbrev mixedPoint_smooth := (sheets P.anchor_smooth S.target_etale).smooth_proj.comp (mixedFirst_smooth P)
abbrev mixedMiddle_smooth := (model_second_smooth P.anchor_smooth S.target_etale).comp (mixedFirst_smooth P)

def mixedArrows : Mixed P → S.Composable :=
  SmoothNativeGroupoid.Realization.lift G S (mixedLast P) (mixedMiddle P) (fun q => q.property.symm)
omit [IsManifold (modelWithCorners m) ∞ B] in
theorem mixedArrows_smooth : ContMDiff (modelWithCorners m) (modelWithCorners n) ∞ (mixedArrows P) :=
  SmoothNativeGroupoid.Realization.lift_smooth G S _ _ (mixedLast_smooth P) (mixedMiddle_smooth P) _

def afterFirst : Mixed P → ActionDomain P :=
  modelLift P.anchor_smooth S.target_etale (fun q => P.act q.val.1) (mixedLast P)
    (fun q => (P.act_anchor q.val.1).trans q.property)
omit [IsManifold (modelWithCorners m) ∞ B] in
theorem afterFirst_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (afterFirst P) :=
  modelLift_smooth P.anchor_smooth S.target_etale _ _ _
    (P.act_smooth.comp (mixedFirst_smooth P)) (mixedLast_smooth P).continuous

def composeArrows : Mixed P → ActionDomain P :=
  modelLift P.anchor_smooth S.target_etale (mixedPoint P) (fun q => G.composition (mixedArrows P q))
    (fun q => q.val.1.property.trans (Operations.Laws.comp_target (G := G) _ _ _).symm)
omit [IsManifold (modelWithCorners m) ∞ B] in
theorem composeArrows_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (composeArrows P) :=
  modelLift_smooth P.anchor_smooth S.target_etale _ _ _ (mixedPoint_smooth P)
    (S.composition_smooth.comp (mixedArrows_smooth P)).continuous

omit [IsManifold (modelWithCorners m) ∞ B] in
theorem mixed_associativity :
    map (composeArrows P) (composeArrows_smooth P) ≫ act P =
      map (afterFirst P) (afterFirst_smooth P) ≫ act P := by
  rw [act, ← map_comp, ← map_comp]
  congr 1
  funext q
  exact P.act_comp q.val.1.val.1 q.val.2 q.val.1.val.2 q.property.symm q.val.1.property

section Generalized
variable {X : Sheaf SmoothOpenSite.topology Type}
  (e : X ⟶ object m E) (g : X ⟶ object n A)
  (he : e ≫ anchor P = g ≫ SmoothNativeGroupoid.Realization.target G S)

def actionPair : X ⟶ object m (ActionDomain P) := (square P).lift e g he
omit [IsManifold (modelWithCorners m) ∞ B] in
@[reassoc (attr := simp)] theorem actionPair_first : actionPair P e g he ≫ first P = e :=
  (square P).lift_fst _ _ _
omit [IsManifold (modelWithCorners m) ∞ B] in
@[reassoc (attr := simp)] theorem actionPair_second : actionPair P e g he ≫ second P = g :=
  (square P).lift_snd _ _ _

def actionMap : X ⟶ object m E := actionPair P e g he ≫ act P
theorem actionMap_projection : actionMap P e g he ≫ projection P = e ≫ projection P := by
  rw [actionMap, Category.assoc, act_projection, ← Category.assoc, actionPair_first]
omit [IsManifold (modelWithCorners m) ∞ B] in
theorem actionMap_anchor : actionMap P e g he ≫ anchor P = g ≫ SmoothNativeGroupoid.Realization.source G S := by
  rw [actionMap, Category.assoc, act_anchor, ← Category.assoc, actionPair_second]

omit [IsManifold (modelWithCorners m) ∞ B] in
theorem actionPair_natural {Y : Sheaf SmoothOpenSite.topology Type} (r : Y ⟶ X) :
    actionPair P (r ≫ e) (r ≫ g) (by simpa only [Category.assoc] using congrArg (r ≫ ·) he) =
      r ≫ actionPair P e g he := by
  apply (square P).hom_ext
  · change _ ≫ first P = _ ≫ first P
    simp
  · change _ ≫ second P = _ ≫ second P
    simp

omit [IsManifold (modelWithCorners m) ∞ B] in
theorem actionMap_natural {Y : Sheaf SmoothOpenSite.topology Type} (r : Y ⟶ X) :
    actionMap P (r ≫ e) (r ≫ g) (by simpa only [Category.assoc] using congrArg (r ≫ ·) he) =
      r ≫ actionMap P e g he := by
  rw [actionMap, actionPair_natural, Category.assoc]
  rfl
end Generalized

def unitPair : E → ActionDomain P :=
  modelLift P.anchor_smooth S.target_etale id (G.unit ∘ P.anchor)
    (fun e => (Operations.Laws.unit_target (G := G) (P.anchor e)).symm)
omit [IsManifold (modelWithCorners m) ∞ B] in
omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem unitPair_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (unitPair P) :=
  modelLift_smooth P.anchor_smooth S.target_etale _ _ _ contMDiff_id
    (S.unit_smooth.comp P.anchor_smooth).continuous

omit [IsManifold (modelWithCorners m) ∞ B] in
omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem unitPair_act : map (unitPair P) (unitPair_smooth P) ≫ act P = 𝟙 _ := by
  rw [act, ← map_comp, ← map_id]
  congr 1
  exact funext P.act_unit

omit [IsManifold (modelWithCorners m) ∞ B] in
theorem unitCompatible {X : Sheaf SmoothOpenSite.topology Type} (e : X ⟶ object m E) :
    e ≫ anchor P = (e ≫ anchor P ≫ (SmoothNativeGroupoid.Realization.operations G S).unit) ≫
      SmoothNativeGroupoid.Realization.target G S := by
  change e ≫ anchor P = (e ≫ anchor P ≫ (SmoothNativeGroupoid.Realization.operations G S).unit) ≫
    (SmoothNativeGroupoid.Realization.operations G S).target
  simp only [Category.assoc, (SmoothNativeGroupoid.Realization.operations G S).unit_target]
  exact (congrArg (fun z => e ≫ z) (Category.comp_id (anchor P))).symm

omit [IsManifold (modelWithCorners m) ∞ B] in
theorem actionMap_unit {X : Sheaf SmoothOpenSite.topology Type} (e : X ⟶ object m E) :
    actionMap P e (e ≫ anchor P ≫ (SmoothNativeGroupoid.Realization.operations G S).unit)
      (unitCompatible P e) = e := by
  unfold actionMap
  have he : actionPair P e (e ≫ anchor P ≫ (SmoothNativeGroupoid.Realization.operations G S).unit) (unitCompatible P e) =
      e ≫ map (unitPair P) (unitPair_smooth P) := by
    apply (square P).hom_ext
    · change _ ≫ first P = _ ≫ first P
      rw [actionPair_first, Category.assoc]
      have hh : map (unitPair P) (unitPair_smooth P) ≫ first P = 𝟙 _ := by
        rw [first, ← map_comp, ← map_id]
        rfl
      rw [hh, Category.comp_id]
    · change _ ≫ second P = _ ≫ second P
      rw [actionPair_second, Category.assoc]
      have hh : map (unitPair P) (unitPair_smooth P) ≫ second P =
          anchor P ≫ (SmoothNativeGroupoid.Realization.operations G S).unit := by
        change map _ _ ≫ map _ _ = map _ _ ≫ map _ _
        rw [← map_comp, ← map_comp]
        rfl
      rw [hh]
  rw [he, Category.assoc, unitPair_act, Category.comp_id]

section MixedMap
variable {X : Sheaf SmoothOpenSite.topology Type}
  (e : X ⟶ object m E) (g h : X ⟶ object n A)
  (hh : e ≫ anchor P = h ≫ SmoothNativeGroupoid.Realization.target G S)
  (hgh : g ≫ SmoothNativeGroupoid.Realization.target G S = h ≫ SmoothNativeGroupoid.Realization.source G S)

def mixedMap : X ⟶ object m (Mixed P) :=
  (mixedSquare P).lift (actionPair P e h hh) g (by
    change actionPair P e h hh ≫ map (mixedAnchor P) (mixedAnchor_smooth P) =
      g ≫ SmoothNativeGroupoid.Realization.target G S
    have he : map (mixedAnchor P) (mixedAnchor_smooth P) =
        second P ≫ SmoothNativeGroupoid.Realization.source G S := map_comp _ _ _ _
    rw [he, ← Category.assoc, actionPair_second]
    exact hgh.symm)

omit [IsManifold (modelWithCorners m) ∞ B] in
@[reassoc (attr := simp)] theorem mixedMap_first :
    mixedMap P e g h hh hgh ≫ map (mixedFirst P) (mixedFirst_smooth P) = actionPair P e h hh :=
  (mixedSquare P).lift_fst _ _ _
omit [IsManifold (modelWithCorners m) ∞ B] in
@[reassoc (attr := simp)] theorem mixedMap_last :
    mixedMap P e g h hh hgh ≫ map (mixedLast P) (mixedLast_smooth P) = g :=
  (mixedSquare P).lift_snd _ _ _

omit [IsManifold (modelWithCorners m) ∞ B] in
@[reassoc (attr := simp)] theorem mixedMap_point :
    mixedMap P e g h hh hgh ≫ map (mixedPoint P) (mixedPoint_smooth P) = e := by
  have he : map (mixedPoint P) (mixedPoint_smooth P) =
      map (mixedFirst P) (mixedFirst_smooth P) ≫ first P :=
    map_comp (mixedFirst P) (fun q : ActionDomain P => q.val.1)
      (mixedFirst_smooth P) (sheets P.anchor_smooth S.target_etale).smooth_proj
  rw [he, ← Category.assoc, mixedMap_first, actionPair_first]

omit [IsManifold (modelWithCorners m) ∞ B] in
@[reassoc (attr := simp)] theorem mixedMap_middle :
    mixedMap P e g h hh hgh ≫ map (mixedMiddle P) (mixedMiddle_smooth P) = h := by
  have he : map (mixedMiddle P) (mixedMiddle_smooth P) =
      map (mixedFirst P) (mixedFirst_smooth P) ≫ second P :=
    map_comp (mixedFirst P) (fun q : ActionDomain P => q.val.2)
      (mixedFirst_smooth P) (model_second_smooth P.anchor_smooth S.target_etale)
  rw [he, ← Category.assoc, mixedMap_first, actionPair_second]

omit [IsManifold (modelWithCorners m) ∞ B] in
theorem mixedMap_arrows :
    mixedMap P e g h hh hgh ≫ map (mixedArrows P) (mixedArrows_smooth P) =
      SmoothNativeGroupoid.Realization.pairMap G S g h hgh := by
  apply (SmoothNativeGroupoid.Realization.square G S).hom_ext
  · change (_ ≫ _) ≫ SmoothNativeGroupoid.Realization.first G S = _ ≫ SmoothNativeGroupoid.Realization.first G S
    rw [SmoothNativeGroupoid.Realization.pairMap_first, Category.assoc]
    have he : map (mixedArrows P) (mixedArrows_smooth P) ≫ SmoothNativeGroupoid.Realization.first G S =
        map (mixedLast P) (mixedLast_smooth P) := (map_comp _ _ _ _).symm
    rw [he, mixedMap_last]
  · change (_ ≫ _) ≫ SmoothNativeGroupoid.Realization.second G S = _ ≫ SmoothNativeGroupoid.Realization.second G S
    rw [SmoothNativeGroupoid.Realization.pairMap_second, Category.assoc]
    have he : map (mixedArrows P) (mixedArrows_smooth P) ≫ SmoothNativeGroupoid.Realization.second G S =
        map (mixedMiddle P) (mixedMiddle_smooth P) := (map_comp _ _ _ _).symm
    rw [he, mixedMap_middle]

omit [IsManifold (modelWithCorners m) ∞ B] in
theorem mixedMap_afterFirst
    (hc : actionMap P e h hh ≫ anchor P = g ≫ SmoothNativeGroupoid.Realization.target G S) :
    mixedMap P e g h hh hgh ≫ map (afterFirst P) (afterFirst_smooth P) =
      actionPair P (actionMap P e h hh) g hc := by
  apply (square P).hom_ext
  · change (_ ≫ _) ≫ first P = _ ≫ first P
    rw [actionPair_first, Category.assoc]
    have he : map (afterFirst P) (afterFirst_smooth P) ≫ first P =
        map (mixedFirst P) (mixedFirst_smooth P) ≫ act P := by
      rw [first, act, ← map_comp, ← map_comp]
      rfl
    rw [he, ← Category.assoc, mixedMap_first]
    rfl
  · change (_ ≫ _) ≫ second P = _ ≫ second P
    rw [actionPair_second, Category.assoc]
    have he : map (afterFirst P) (afterFirst_smooth P) ≫ second P =
        map (mixedLast P) (mixedLast_smooth P) := (map_comp _ _ _ _).symm
    rw [he, mixedMap_last]

omit [IsManifold (modelWithCorners m) ∞ B] in
theorem mixedMap_compose
    (hc : e ≫ anchor P = (SmoothNativeGroupoid.Realization.pairMap G S g h hgh ≫
      map G.composition S.composition_smooth) ≫ SmoothNativeGroupoid.Realization.target G S) :
    mixedMap P e g h hh hgh ≫ map (composeArrows P) (composeArrows_smooth P) =
      actionPair P e (SmoothNativeGroupoid.Realization.pairMap G S g h hgh ≫
        map G.composition S.composition_smooth) hc := by
  apply (square P).hom_ext
  · change (_ ≫ _) ≫ first P = _ ≫ first P
    rw [actionPair_first, Category.assoc]
    have he : map (composeArrows P) (composeArrows_smooth P) ≫ first P =
        map (mixedPoint P) (mixedPoint_smooth P) := (map_comp _ _ _ _).symm
    rw [he, mixedMap_point]
  · change (_ ≫ _) ≫ second P = _ ≫ second P
    rw [actionPair_second, Category.assoc]
    have he : map (composeArrows P) (composeArrows_smooth P) ≫ second P =
        map (mixedArrows P) (mixedArrows_smooth P) ≫ map G.composition S.composition_smooth := by
      rw [second, ← map_comp, ← map_comp]
      rfl
    rw [he, ← Category.assoc, mixedMap_arrows]

omit [IsManifold (modelWithCorners m) ∞ B] in
theorem actionMap_composition
    (hc : e ≫ anchor P = (SmoothNativeGroupoid.Realization.pairMap G S g h hgh ≫
      map G.composition S.composition_smooth) ≫ SmoothNativeGroupoid.Realization.target G S)
    (ha : actionMap P e h hh ≫ anchor P = g ≫ SmoothNativeGroupoid.Realization.target G S) :
    actionMap P e (SmoothNativeGroupoid.Realization.pairMap G S g h hgh ≫
        map G.composition S.composition_smooth) hc =
      actionMap P (actionMap P e h hh) g ha := by
  change actionPair P e (SmoothNativeGroupoid.Realization.pairMap G S g h hgh ≫
    map G.composition S.composition_smooth) hc ≫ act P =
    actionPair P (actionMap P e h hh) g ha ≫ act P
  rw [← mixedMap_compose P e g h hh hgh hc, ← mixedMap_afterFirst P e g h hh hgh ha]
  simp only [Category.assoc]
  exact congrArg (fun z => mixedMap P e g h hh hgh ≫ z) (mixed_associativity P)
end MixedMap

/-- The intermediate generalized action is derived from native smooth operations
and the proved represented mixed-domain equations. -/
def totalAction : SheafGroupoid.Bundle.FromTotal.Action
    (SmoothNativeGroupoid.Realization.operations G S) (projection P) (anchor P) where
  act e _ _ g he := actionMap P e g.map (he.trans g.target.symm)
  projection e _ _ g he := actionMap_projection P e g.map (he.trans g.target.symm)
  anchor e _ _ g he := (actionMap_anchor P e g.map (he.trans g.target.symm)).trans g.source
  act_id e := actionMap_unit P e
  act_comp e _ _ _ g h he := by
    simp only [SheafGroupoid.Operations.Arrow.comp, SmoothNativeGroupoid.Realization.operations,
      SmoothNativeGroupoid.Realization.pairMap_composition]
    exact actionMap_composition P e g.map h.map (he.trans h.target.symm)
      (g.target.trans h.source.symm) _ _
  natural r e _ _ g he := actionMap_natural P e g.map (he.trans g.target.symm) r

/-- Every native smooth right action gives the existing split-family action. -/
def toAction : SheafGroupoid.Bundle.Action
    (SmoothNativeGroupoid.Realization.operations G S) (object m B) := (totalAction P).toAction

end SquareKit.SmoothNativePrincipalBundle.Realization

namespace SquareKit.SmoothNativePrincipalBundle.Principal.Realization
open CategoryTheory CategoryTheory.Limits ManifoldRealization SmoothEtalePullback SmoothNativeGroupoid
open SmoothNativePrincipalBundle.Realization
open scoped Manifold ContDiff
variable {m n : ℕ} {O A B E : Type}
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace E] [ChartedSpace (Space m) E] [IsManifold (modelWithCorners m) ∞ E]
  {G : Operations O A} [G.Laws] {S : G.Geometry (n := n)}
  (P : Principal (m := m) (B := B) (E := E) G S)

omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
/-- The derived geometric pairing gives the actual all-stage principal square. -/
theorem action_isPullback : IsPullback (act P.toRightAction) (first P.toRightAction)
    (projection P.toRightAction) (projection P.toRightAction) := by
  refine (model_isPullback P.projection_etale.contMDiff P.projection_etale).of_iso'
    (diffeomorphIso P.actionPairing) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id]
    change map P.actionPairing P.actionPairing.contMDiff_toFun ≫ map _ _ = act P.toRightAction
    rw [← map_comp]
    rfl
  · simp only [Iso.refl_hom, Category.comp_id]
    change map P.actionPairing P.actionPairing.contMDiff_toFun ≫ map _ _ = first P.toRightAction
    rw [← map_comp]
    rfl
  · simp
  · simp

omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem projection_isLocallySurjective : Presheaf.IsLocallySurjective SmoothOpenSite.topology
    (projection P.toRightAction).hom :=
  SmoothEtaleMaps.map_isLocallySurjective P.projection P.projection_etale P.projection_surjective

theorem unique_transport {T : Sheaf SmoothOpenSite.topology Type}
    {x y : (SmoothNativeGroupoid.Realization.operations G S).Object T}
    (e f : T ⟶ object m E) (he : e ≫ anchor P.toRightAction = x.map)
    (hf : f ≫ anchor P.toRightAction = y.map)
    (hp : e ≫ projection P.toRightAction = f ≫ projection P.toRightAction) :
    ∃! g : (SmoothNativeGroupoid.Realization.operations G S).Arrow y x,
      (totalAction P.toRightAction).act e g he = f := by
  let d := (action_isPullback P).lift f e hp.symm
  have hda : d ≫ act P.toRightAction = f := (action_isPullback P).lift_fst _ _ _
  have hdf : d ≫ first P.toRightAction = e := (action_isPullback P).lift_snd _ _ _
  let g : (SmoothNativeGroupoid.Realization.operations G S).Arrow y x := {
    map := d ≫ second P.toRightAction
    source := by
      change (d ≫ second P.toRightAction) ≫ SmoothNativeGroupoid.Realization.source G S = y.map
      rw [Category.assoc, ← act_anchor, ← Category.assoc, hda]
      exact hf
    target := by
      change (d ≫ second P.toRightAction) ≫ SmoothNativeGroupoid.Realization.target G S = x.map
      have hw : first P.toRightAction ≫ anchor P.toRightAction =
          second P.toRightAction ≫ SmoothNativeGroupoid.Realization.target G S := (square P.toRightAction).w
      rw [Category.assoc, ← hw, ← Category.assoc, hdf]
      exact he }
  have hd : actionPair P.toRightAction e g.map (he.trans g.target.symm) = d := by
    apply (square P.toRightAction).hom_ext
    · exact (actionPair_first _ _ _ _).trans hdf.symm
    · exact actionPair_second _ _ _ _
  refine ⟨g, ?_, ?_⟩
  · change actionPair P.toRightAction e g.map (he.trans g.target.symm) ≫ act P.toRightAction = f
    rw [hd, hda]
  · intro h hh
    have hd' : actionPair P.toRightAction e h.map (he.trans h.target.symm) = d := by
      apply (action_isPullback P).hom_ext
      · exact hh.trans hda.symm
      · exact (actionPair_first _ _ _ _).trans hdf.symm
    apply SheafGroupoid.Operations.Arrow.ext
    exact (actionPair_second P.toRightAction e h.map (he.trans h.target.symm)).symm.trans
      (congrArg (fun z => z ≫ second P.toRightAction) hd')

/-- Native pointwise principality becomes principality at every sheaf stage. -/
def toPrincipal : SheafGroupoid.Bundle.Principal
    (SmoothNativeGroupoid.Realization.operations G S) (object m B) :=
  (totalAction P.toRightAction).toPrincipal (unique_transport P) (projection_isLocallySurjective P)

end SquareKit.SmoothNativePrincipalBundle.Principal.Realization
