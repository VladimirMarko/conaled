import SquareKit.SmoothNativeBibundle
import SquareKit.SheafGroupoidLeftActionFromTotal

/-! Native commuting actions on actual carriers, with all smooth biequivariant maps. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothNativeBibundle.Realization
open CategoryTheory CategoryTheory.Limits ManifoldRealization SmoothEtalePullback SmoothNativeGroupoid
open scoped Manifold ContDiff
variable {m n : ℕ} {B C O A E : Type}
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace C] [ChartedSpace (Space m) C] [IsManifold (modelWithCorners m) ∞ C]
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  [TopologicalSpace E] [ChartedSpace (Space m) E] [IsManifold (modelWithCorners m) ∞ E]
  (G : Operations B C) [G.Laws] (SG : G.Geometry (n := m))
  {H : Operations O A} [H.Laws] {SH : H.Geometry (n := n)}


variable (P : Bibundle (E := E) G SG H SH)

abbrev ActionDomain := P.LeftDomain
abbrev projection := SmoothNativePrincipalBundle.Realization.projection P.right.toRightAction
abbrev anchor := SmoothNativePrincipalBundle.Realization.anchor P.right.toRightAction
abbrev first := map (n := m) (m := m) (fun q : ActionDomain G SG P => q.val.1)
  (sheets P.right.projection_smooth SG.source_etale).smooth_proj
abbrev second := map (fun q : ActionDomain G SG P => q.val.2)
  (model_second_smooth P.right.projection_smooth SG.source_etale)
abbrev square := model_isPullback P.right.projection_smooth SG.source_etale
abbrev act := map P.left.act P.left.smooth

omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem act_projection : act G SG P ≫ projection G SG P =
    second G SG P ≫ SmoothNativeGroupoid.Realization.target G SG := by
  change map _ _ ≫ map _ _ = map _ _ ≫ map _ _
  rw [← map_comp, ← map_comp]
  congr 1
  exact funext P.left.projection

omit [IsManifold (modelWithCorners m) ∞ B] [IsManifold (modelWithCorners m) ∞ C] [IsManifold (modelWithCorners n) ∞ A] in
theorem act_anchor : act G SG P ≫ anchor G SG P = first G SG P ≫ anchor G SG P := by
  change map _ _ ≫ map _ _ = map _ _ ≫ map _ _
  rw [← map_comp, ← map_comp]
  congr 1
  exact funext P.left.anchor

abbrev mixedAnchor : ActionDomain G SG P → B := fun q => G.target q.val.2
abbrev mixedAnchor_smooth := SG.target_etale.contMDiff.comp (model_second_smooth P.right.projection_smooth SG.source_etale)
abbrev Mixed := Model (mixedAnchor_smooth G SG P) SG.source_etale
abbrev mixedFirst : Mixed G SG P → ActionDomain G SG P := fun q => q.val.1
abbrev mixedLast : Mixed G SG P → C := fun q => q.val.2
omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem mixedFirst_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (mixedFirst G SG P) :=
  (sheets (mixedAnchor_smooth G SG P) SG.source_etale).smooth_proj
abbrev mixedLast_smooth := model_second_smooth (mixedAnchor_smooth G SG P) SG.source_etale
abbrev mixedSquare := model_isPullback (mixedAnchor_smooth G SG P) SG.source_etale
abbrev mixedPoint : Mixed G SG P → E := fun q => q.val.1.val.1
abbrev mixedMiddle : Mixed G SG P → C := fun q => q.val.1.val.2
abbrev mixedPoint_smooth := (sheets P.right.projection_smooth SG.source_etale).smooth_proj.comp (mixedFirst_smooth G SG P)
abbrev mixedMiddle_smooth := (model_second_smooth P.right.projection_smooth SG.source_etale).comp (mixedFirst_smooth G SG P)

def mixedArrows : Mixed G SG P → SG.Composable :=
  SmoothNativeGroupoid.Realization.lift G SG (mixedMiddle G SG P) (mixedLast G SG P) (fun q => q.property)
omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem mixedArrows_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (mixedArrows G SG P) :=
  SmoothNativeGroupoid.Realization.lift_smooth G SG _ _ (mixedMiddle_smooth G SG P) (mixedLast_smooth G SG P) _

def afterFirst : Mixed G SG P → ActionDomain G SG P :=
  modelLift P.right.projection_smooth SG.source_etale (fun q => P.left.act q.val.1) (mixedLast G SG P)
    (fun q => (P.left.projection q.val.1).trans q.property)
omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem afterFirst_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (afterFirst G SG P) :=
  modelLift_smooth P.right.projection_smooth SG.source_etale _ _ _
    (P.left.smooth.comp (mixedFirst_smooth G SG P)) (mixedLast_smooth G SG P).continuous

def composeArrows : Mixed G SG P → ActionDomain G SG P :=
  modelLift P.right.projection_smooth SG.source_etale (mixedPoint G SG P) (fun q => G.composition (mixedArrows G SG P q))
    (fun q => q.val.1.property.trans (Operations.Laws.comp_source (G := G) _ _ _).symm)
omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem composeArrows_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (composeArrows G SG P) :=
  modelLift_smooth P.right.projection_smooth SG.source_etale _ _ _ (mixedPoint_smooth G SG P)
    (SG.composition_smooth.comp (mixedArrows_smooth G SG P)).continuous

omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem mixed_associativity :
    map (composeArrows G SG P) (composeArrows_smooth G SG P) ≫ act G SG P =
      map (afterFirst G SG P) (afterFirst_smooth G SG P) ≫ act G SG P := by
  rw [act, ← map_comp, ← map_comp]
  congr 1
  funext q
  exact P.left.comp q.val.1.val.1 q.val.1.val.2 q.val.2 q.property q.val.1.property

section Generalized
variable {X : Sheaf SmoothOpenSite.topology Type}
  (e : X ⟶ object m E) (g : X ⟶ object m C)
  (he : e ≫ projection G SG P = g ≫ SmoothNativeGroupoid.Realization.source G SG)

def actionPair : X ⟶ object m (ActionDomain G SG P) := (square G SG P).lift e g he
omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
@[reassoc (attr := simp)] theorem actionPair_first : actionPair G SG P e g he ≫ first G SG P = e :=
  (square G SG P).lift_fst _ _ _
omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
@[reassoc (attr := simp)] theorem actionPair_second : actionPair G SG P e g he ≫ second G SG P = g :=
  (square G SG P).lift_snd _ _ _

def actionMap : X ⟶ object m E := actionPair G SG P e g he ≫ act G SG P
omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem actionMap_projection : actionMap G SG P e g he ≫ projection G SG P =
    g ≫ SmoothNativeGroupoid.Realization.target G SG := by
  rw [actionMap, Category.assoc, act_projection, ← Category.assoc, actionPair_second]
omit [IsManifold (modelWithCorners n) ∞ A] in
theorem actionMap_anchor : actionMap G SG P e g he ≫ anchor G SG P = e ≫ anchor G SG P := by
  rw [actionMap, Category.assoc, act_anchor, ← Category.assoc, actionPair_first]

omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem actionPair_natural {Y : Sheaf SmoothOpenSite.topology Type} (r : Y ⟶ X) :
    actionPair G SG P (r ≫ e) (r ≫ g) (by simpa only [Category.assoc] using congrArg (r ≫ ·) he) =
      r ≫ actionPair G SG P e g he := by
  apply (square G SG P).hom_ext
  · change _ ≫ first G SG P = _ ≫ first G SG P
    simp
  · change _ ≫ second G SG P = _ ≫ second G SG P
    simp

omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem actionMap_natural {Y : Sheaf SmoothOpenSite.topology Type} (r : Y ⟶ X) :
    actionMap G SG P (r ≫ e) (r ≫ g) (by simpa only [Category.assoc] using congrArg (r ≫ ·) he) =
      r ≫ actionMap G SG P e g he := by
  rw [actionMap, actionPair_natural, Category.assoc]
  rfl
end Generalized

def unitPair : E → ActionDomain G SG P :=
  modelLift P.right.projection_smooth SG.source_etale id (G.unit ∘ P.right.projection)
    (fun e => (Operations.Laws.unit_source (G := G) (P.right.projection e)).symm)
omit [IsManifold (modelWithCorners m) ∞ B] [IsManifold (modelWithCorners m) ∞ C] [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem unitPair_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (unitPair G SG P) :=
  modelLift_smooth P.right.projection_smooth SG.source_etale _ _ _ contMDiff_id
    (SG.unit_smooth.comp P.right.projection_smooth).continuous

omit [IsManifold (modelWithCorners m) ∞ B] [IsManifold (modelWithCorners m) ∞ C] [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem unitPair_act : map (unitPair G SG P) (unitPair_smooth G SG P) ≫ act G SG P = 𝟙 _ := by
  rw [act, ← map_comp, ← map_id]
  congr 1
  exact funext P.left.unit

omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem unitCompatible {X : Sheaf SmoothOpenSite.topology Type} (e : X ⟶ object m E) :
    e ≫ projection G SG P = (e ≫ projection G SG P ≫ (SmoothNativeGroupoid.Realization.operations G SG).unit) ≫
      SmoothNativeGroupoid.Realization.source G SG := by
  change e ≫ projection G SG P = (e ≫ projection G SG P ≫ (SmoothNativeGroupoid.Realization.operations G SG).unit) ≫
    (SmoothNativeGroupoid.Realization.operations G SG).source
  simp only [Category.assoc, (SmoothNativeGroupoid.Realization.operations G SG).unit_source]
  exact (congrArg (fun z => e ≫ z) (Category.comp_id (projection G SG P))).symm

omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem actionMap_unit {X : Sheaf SmoothOpenSite.topology Type} (e : X ⟶ object m E) :
    actionMap G SG P e (e ≫ projection G SG P ≫ (SmoothNativeGroupoid.Realization.operations G SG).unit)
      (unitCompatible G SG P e) = e := by
  unfold actionMap
  have he : actionPair G SG P e (e ≫ projection G SG P ≫ (SmoothNativeGroupoid.Realization.operations G SG).unit) (unitCompatible G SG P e) =
      e ≫ map (unitPair G SG P) (unitPair_smooth G SG P) := by
    apply (square G SG P).hom_ext
    · change _ ≫ first G SG P = _ ≫ first G SG P
      rw [actionPair_first, Category.assoc]
      have hh : map (unitPair G SG P) (unitPair_smooth G SG P) ≫ first G SG P = 𝟙 _ := by
        rw [first, ← map_comp, ← map_id]
        rfl
      rw [hh, Category.comp_id]
    · change _ ≫ second G SG P = _ ≫ second G SG P
      rw [actionPair_second, Category.assoc]
      have hh : map (unitPair G SG P) (unitPair_smooth G SG P) ≫ second G SG P =
          projection G SG P ≫ (SmoothNativeGroupoid.Realization.operations G SG).unit := by
        change map _ _ ≫ map _ _ = map _ _ ≫ map _ _
        rw [← map_comp, ← map_comp]
        rfl
      rw [hh]
  rw [he, Category.assoc, unitPair_act, Category.comp_id]

section MixedMap
variable {X : Sheaf SmoothOpenSite.topology Type}
  (e : X ⟶ object m E) (g h : X ⟶ object m C)
  (hh : e ≫ projection G SG P = h ≫ SmoothNativeGroupoid.Realization.source G SG)
  (hgh : g ≫ SmoothNativeGroupoid.Realization.source G SG = h ≫ SmoothNativeGroupoid.Realization.target G SG)

def mixedMap : X ⟶ object m (Mixed G SG P) :=
  (mixedSquare G SG P).lift (actionPair G SG P e h hh) g (by
    change actionPair G SG P e h hh ≫ map (mixedAnchor G SG P) (mixedAnchor_smooth G SG P) =
      g ≫ SmoothNativeGroupoid.Realization.source G SG
    have he : map (mixedAnchor G SG P) (mixedAnchor_smooth G SG P) =
        second G SG P ≫ SmoothNativeGroupoid.Realization.target G SG := map_comp _ _ _ _
    rw [he, ← Category.assoc, actionPair_second]
    exact hgh.symm)

omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
@[reassoc (attr := simp)] theorem mixedMap_first :
    mixedMap G SG P e g h hh hgh ≫ map (mixedFirst G SG P) (mixedFirst_smooth G SG P) = actionPair G SG P e h hh :=
  (mixedSquare G SG P).lift_fst _ _ _
omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
@[reassoc (attr := simp)] theorem mixedMap_last :
    mixedMap G SG P e g h hh hgh ≫ map (mixedLast G SG P) (mixedLast_smooth G SG P) = g :=
  (mixedSquare G SG P).lift_snd _ _ _

omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
@[reassoc (attr := simp)] theorem mixedMap_point :
    mixedMap G SG P e g h hh hgh ≫ map (mixedPoint G SG P) (mixedPoint_smooth G SG P) = e := by
  have he : map (mixedPoint G SG P) (mixedPoint_smooth G SG P) =
      map (mixedFirst G SG P) (mixedFirst_smooth G SG P) ≫ first G SG P :=
    map_comp (mixedFirst G SG P) (fun q : ActionDomain G SG P => q.val.1)
      (mixedFirst_smooth G SG P) (sheets P.right.projection_smooth SG.source_etale).smooth_proj
  rw [he, ← Category.assoc, mixedMap_first, actionPair_first]

omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
@[reassoc (attr := simp)] theorem mixedMap_middle :
    mixedMap G SG P e g h hh hgh ≫ map (mixedMiddle G SG P) (mixedMiddle_smooth G SG P) = h := by
  have he : map (mixedMiddle G SG P) (mixedMiddle_smooth G SG P) =
      map (mixedFirst G SG P) (mixedFirst_smooth G SG P) ≫ second G SG P :=
    map_comp (mixedFirst G SG P) (fun q : ActionDomain G SG P => q.val.2)
      (mixedFirst_smooth G SG P) (model_second_smooth P.right.projection_smooth SG.source_etale)
  rw [he, ← Category.assoc, mixedMap_first, actionPair_second]

omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem mixedMap_arrows :
    mixedMap G SG P e g h hh hgh ≫ map (mixedArrows G SG P) (mixedArrows_smooth G SG P) =
      SmoothNativeGroupoid.Realization.pairMap G SG h g hgh.symm := by
  apply (SmoothNativeGroupoid.Realization.square G SG).hom_ext
  · change (_ ≫ _) ≫ SmoothNativeGroupoid.Realization.first G SG = _ ≫ SmoothNativeGroupoid.Realization.first G SG
    rw [SmoothNativeGroupoid.Realization.pairMap_first, Category.assoc]
    have he : map (mixedArrows G SG P) (mixedArrows_smooth G SG P) ≫ SmoothNativeGroupoid.Realization.first G SG =
        map (mixedMiddle G SG P) (mixedMiddle_smooth G SG P) := (map_comp _ _ _ _).symm
    rw [he, mixedMap_middle]
  · change (_ ≫ _) ≫ SmoothNativeGroupoid.Realization.second G SG = _ ≫ SmoothNativeGroupoid.Realization.second G SG
    rw [SmoothNativeGroupoid.Realization.pairMap_second, Category.assoc]
    have he : map (mixedArrows G SG P) (mixedArrows_smooth G SG P) ≫ SmoothNativeGroupoid.Realization.second G SG =
        map (mixedLast G SG P) (mixedLast_smooth G SG P) := (map_comp _ _ _ _).symm
    rw [he, mixedMap_last]

omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem mixedMap_afterFirst
    (hc : actionMap G SG P e h hh ≫ projection G SG P = g ≫ SmoothNativeGroupoid.Realization.source G SG) :
    mixedMap G SG P e g h hh hgh ≫ map (afterFirst G SG P) (afterFirst_smooth G SG P) =
      actionPair G SG P (actionMap G SG P e h hh) g hc := by
  apply (square G SG P).hom_ext
  · change (_ ≫ _) ≫ first G SG P = _ ≫ first G SG P
    rw [actionPair_first, Category.assoc]
    have he : map (afterFirst G SG P) (afterFirst_smooth G SG P) ≫ first G SG P =
        map (mixedFirst G SG P) (mixedFirst_smooth G SG P) ≫ act G SG P := by
      rw [first, act, ← map_comp, ← map_comp]
      rfl
    rw [he, ← Category.assoc, mixedMap_first]
    rfl
  · change (_ ≫ _) ≫ second G SG P = _ ≫ second G SG P
    rw [actionPair_second, Category.assoc]
    have he : map (afterFirst G SG P) (afterFirst_smooth G SG P) ≫ second G SG P =
        map (mixedLast G SG P) (mixedLast_smooth G SG P) := (map_comp _ _ _ _).symm
    rw [he, mixedMap_last]

omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem mixedMap_compose
    (hc : e ≫ projection G SG P = (SmoothNativeGroupoid.Realization.pairMap G SG h g hgh.symm ≫
      map G.composition SG.composition_smooth) ≫ SmoothNativeGroupoid.Realization.source G SG) :
    mixedMap G SG P e g h hh hgh ≫ map (composeArrows G SG P) (composeArrows_smooth G SG P) =
      actionPair G SG P e (SmoothNativeGroupoid.Realization.pairMap G SG h g hgh.symm ≫
        map G.composition SG.composition_smooth) hc := by
  apply (square G SG P).hom_ext
  · change (_ ≫ _) ≫ first G SG P = _ ≫ first G SG P
    rw [actionPair_first, Category.assoc]
    have he : map (composeArrows G SG P) (composeArrows_smooth G SG P) ≫ first G SG P =
        map (mixedPoint G SG P) (mixedPoint_smooth G SG P) := (map_comp _ _ _ _).symm
    rw [he, mixedMap_point]
  · change (_ ≫ _) ≫ second G SG P = _ ≫ second G SG P
    rw [actionPair_second, Category.assoc]
    have he : map (composeArrows G SG P) (composeArrows_smooth G SG P) ≫ second G SG P =
        map (mixedArrows G SG P) (mixedArrows_smooth G SG P) ≫ map G.composition SG.composition_smooth := by
      rw [second, ← map_comp, ← map_comp]
      rfl
    rw [he, ← Category.assoc, mixedMap_arrows]

omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem actionMap_composition
    (hc : e ≫ projection G SG P = (SmoothNativeGroupoid.Realization.pairMap G SG h g hgh.symm ≫
      map G.composition SG.composition_smooth) ≫ SmoothNativeGroupoid.Realization.source G SG)
    (ha : actionMap G SG P e h hh ≫ projection G SG P = g ≫ SmoothNativeGroupoid.Realization.source G SG) :
    actionMap G SG P e (SmoothNativeGroupoid.Realization.pairMap G SG h g hgh.symm ≫
        map G.composition SG.composition_smooth) hc =
      actionMap G SG P (actionMap G SG P e h hh) g ha := by
  change actionPair G SG P e (SmoothNativeGroupoid.Realization.pairMap G SG h g hgh.symm ≫
    map G.composition SG.composition_smooth) hc ≫ act G SG P =
    actionPair G SG P (actionMap G SG P e h hh) g ha ≫ act G SG P
  rw [← mixedMap_compose G SG P e g h hh hgh hc, ← mixedMap_afterFirst G SG P e g h hh hgh ha]
  simp only [Category.assoc]
  exact congrArg (fun z => mixedMap G SG P e g h hh hgh ≫ z) (mixed_associativity G SG P)
end MixedMap


/-- The mixed domain retains a point, a left arrow and a right arrow. -/
abbrev crossAnchor : ActionDomain G SG P → O := fun q => P.right.anchor q.val.1
abbrev crossAnchor_smooth := P.right.anchor_smooth.comp
  (sheets P.right.projection_smooth SG.source_etale).smooth_proj
abbrev Cross := Model (crossAnchor_smooth G SG P) SH.target_etale
abbrev crossFirst : Cross G SG P → ActionDomain G SG P := fun q => q.val.1
abbrev crossLast : Cross G SG P → A := fun q => q.val.2
omit [IsManifold (modelWithCorners m) ∞ B] [IsManifold (modelWithCorners m) ∞ C] [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
theorem crossFirst_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (crossFirst G SG P) :=
  (sheets (crossAnchor_smooth G SG P) SH.target_etale).smooth_proj
abbrev crossLast_smooth := model_second_smooth (crossAnchor_smooth G SG P) SH.target_etale
abbrev crossSquare := model_isPullback (crossAnchor_smooth G SG P) SH.target_etale
abbrev crossPoint : Cross G SG P → E := fun q => q.val.1.val.1
abbrev crossMiddle : Cross G SG P → C := fun q => q.val.1.val.2
abbrev crossPoint_smooth := (sheets P.right.projection_smooth SG.source_etale).smooth_proj.comp
  (crossFirst_smooth G SG P)
abbrev crossMiddle_smooth := (model_second_smooth P.right.projection_smooth SG.source_etale).comp
  (crossFirst_smooth G SG P)

abbrev rightPair : Cross G SG P → SmoothNativePrincipalBundle.Realization.ActionDomain P.right.toRightAction :=
  modelLift P.right.anchor_smooth SH.target_etale (crossPoint G SG P) (crossLast G SG P) (fun q => q.property)
omit [IsManifold (modelWithCorners m) ∞ B] [IsManifold (modelWithCorners m) ∞ C] in
theorem rightPair_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (rightPair G SG P) :=
  modelLift_smooth _ _ _ _ _ (crossPoint_smooth G SG P) (crossLast_smooth G SG P).continuous

def leftAfterRight : Cross G SG P → ActionDomain G SG P :=
  modelLift P.right.projection_smooth SG.source_etale
    (fun q => P.right.act (rightPair G SG P q)) (crossMiddle G SG P)
    (fun q => (P.right.invariant (rightPair G SG P q)).trans q.val.1.property)
theorem leftAfterRight_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (leftAfterRight G SG P) :=
  modelLift_smooth _ _ _ _ _ (P.right.act_smooth.comp (rightPair_smooth G SG P))
    (crossMiddle_smooth G SG P).continuous

def rightAfterLeft : Cross G SG P → SmoothNativePrincipalBundle.Realization.ActionDomain P.right.toRightAction :=
  modelLift P.right.anchor_smooth SH.target_etale (fun q => P.left.act q.val.1) (crossLast G SG P)
    (fun q => (P.left.anchor q.val.1).trans q.property)
omit [IsManifold (modelWithCorners m) ∞ B] [IsManifold (modelWithCorners m) ∞ C] in
theorem rightAfterLeft_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (rightAfterLeft G SG P) :=
  modelLift_smooth _ _ _ _ _ (P.left.smooth.comp (crossFirst_smooth G SG P))
    (crossLast_smooth G SG P).continuous

theorem cross_commute : map (leftAfterRight G SG P) (leftAfterRight_smooth G SG P) ≫ act G SG P =
    map (rightAfterLeft G SG P) (rightAfterLeft_smooth G SG P) ≫
      SmoothNativePrincipalBundle.Realization.act P.right.toRightAction := by
  change map _ _ ≫ map _ _ = map _ _ ≫ map _ _
  rw [← map_comp, ← map_comp]
  congr 1
  exact funext (fun q => P.left.commute q.val.1.val.1 q.val.1.val.2 q.val.2 q.val.1.property q.property)

section CrossMap
variable {X : Sheaf SmoothOpenSite.topology Type}
  (e : X ⟶ object m E) (g : X ⟶ object m C) (h : X ⟶ object n A)
  (hg : e ≫ projection G SG P = g ≫ SmoothNativeGroupoid.Realization.source G SG)
  (hh : e ≫ anchor G SG P = h ≫ SmoothNativeGroupoid.Realization.target H SH)

def crossMap : X ⟶ object m (Cross G SG P) :=
  (crossSquare G SG P).lift (actionPair G SG P e g hg) h (by
    change actionPair G SG P e g hg ≫ map (crossAnchor G SG P) (crossAnchor_smooth G SG P) = _
    have he : map (crossAnchor G SG P) (crossAnchor_smooth G SG P) = first G SG P ≫ anchor G SG P :=
      map_comp _ _ _ _
    rw [he, ← Category.assoc, actionPair_first]
    exact hh)
@[reassoc (attr := simp)] theorem crossMap_first :
    crossMap G SG P e g h hg hh ≫ map (crossFirst G SG P) (crossFirst_smooth G SG P) = actionPair G SG P e g hg :=
  (crossSquare G SG P).lift_fst _ _ _
@[reassoc (attr := simp)] theorem crossMap_last :
    crossMap G SG P e g h hg hh ≫ map (crossLast G SG P) (crossLast_smooth G SG P) = h :=
  (crossSquare G SG P).lift_snd _ _ _
@[reassoc (attr := simp)] theorem crossMap_point :
    crossMap G SG P e g h hg hh ≫ map (crossPoint G SG P) (crossPoint_smooth G SG P) = e := by
  have he : map (crossPoint G SG P) (crossPoint_smooth G SG P) =
      map (crossFirst G SG P) (crossFirst_smooth G SG P) ≫ first G SG P :=
    map_comp (crossFirst G SG P) (fun q : ActionDomain G SG P => q.val.1)
      (crossFirst_smooth G SG P) (sheets P.right.projection_smooth SG.source_etale).smooth_proj
  rw [he, ← Category.assoc, crossMap_first, actionPair_first]
@[reassoc (attr := simp)] theorem crossMap_middle :
    crossMap G SG P e g h hg hh ≫ map (crossMiddle G SG P) (crossMiddle_smooth G SG P) = g := by
  have he : map (crossMiddle G SG P) (crossMiddle_smooth G SG P) =
      map (crossFirst G SG P) (crossFirst_smooth G SG P) ≫ second G SG P :=
    map_comp (crossFirst G SG P) (fun q : ActionDomain G SG P => q.val.2)
      (crossFirst_smooth G SG P) (model_second_smooth P.right.projection_smooth SG.source_etale)
  rw [he, ← Category.assoc, crossMap_first, actionPair_second]


theorem crossMap_rightPair :
    crossMap G SG P e g h hg hh ≫ map (rightPair G SG P) (rightPair_smooth G SG P) = SmoothNativePrincipalBundle.Realization.actionPair P.right.toRightAction e h hh := by
  apply (SmoothNativePrincipalBundle.Realization.square P.right.toRightAction).hom_ext
  · change (_ ≫ _) ≫ SmoothNativePrincipalBundle.Realization.first P.right.toRightAction = _ ≫ SmoothNativePrincipalBundle.Realization.first P.right.toRightAction
    rw [SmoothNativePrincipalBundle.Realization.actionPair_first, Category.assoc]
    have he : map (rightPair G SG P) (rightPair_smooth G SG P) ≫ SmoothNativePrincipalBundle.Realization.first P.right.toRightAction =
        map (crossPoint G SG P) (crossPoint_smooth G SG P) := (map_comp _ _ _ _).symm
    rw [he, crossMap_point]
  · change (_ ≫ _) ≫ SmoothNativePrincipalBundle.Realization.second P.right.toRightAction = _ ≫ SmoothNativePrincipalBundle.Realization.second P.right.toRightAction
    rw [SmoothNativePrincipalBundle.Realization.actionPair_second, Category.assoc]
    have he : map (rightPair G SG P) (rightPair_smooth G SG P) ≫ SmoothNativePrincipalBundle.Realization.second P.right.toRightAction =
        map (crossLast G SG P) (crossLast_smooth G SG P) := (map_comp _ _ _ _).symm
    rw [he, crossMap_last]

theorem crossMap_leftAfterRight
    (hc : SmoothNativePrincipalBundle.Realization.actionMap P.right.toRightAction e h hh ≫ projection G SG P = g ≫ SmoothNativeGroupoid.Realization.source G SG) :
    crossMap G SG P e g h hg hh ≫ map (leftAfterRight G SG P) (leftAfterRight_smooth G SG P) =
      actionPair G SG P (SmoothNativePrincipalBundle.Realization.actionMap P.right.toRightAction e h hh) g hc := by
  apply (square G SG P).hom_ext
  · change (_ ≫ _) ≫ first G SG P = _ ≫ first G SG P
    rw [actionPair_first, Category.assoc]
    have he : map (leftAfterRight G SG P) (leftAfterRight_smooth G SG P) ≫ first G SG P =
        map (rightPair G SG P) (rightPair_smooth G SG P) ≫ SmoothNativePrincipalBundle.Realization.act P.right.toRightAction := by
      change map _ _ ≫ map _ _ = map _ _ ≫ map _ _
      rw [← map_comp, ← map_comp]
      rfl
    rw [he, ← Category.assoc, crossMap_rightPair]
    rfl
  · change (_ ≫ _) ≫ second G SG P = _ ≫ second G SG P
    rw [actionPair_second, Category.assoc]
    have he : map (leftAfterRight G SG P) (leftAfterRight_smooth G SG P) ≫ second G SG P =
        map (crossMiddle G SG P) (crossMiddle_smooth G SG P) := (map_comp _ _ _ _).symm
    rw [he, crossMap_middle]

theorem crossMap_rightAfterLeft
    (hc : actionMap G SG P e g hg ≫ anchor G SG P = h ≫ SmoothNativeGroupoid.Realization.target H SH) :
    crossMap G SG P e g h hg hh ≫ map (rightAfterLeft G SG P) (rightAfterLeft_smooth G SG P) =
      SmoothNativePrincipalBundle.Realization.actionPair P.right.toRightAction (actionMap G SG P e g hg) h hc := by
  apply (SmoothNativePrincipalBundle.Realization.square P.right.toRightAction).hom_ext
  · change (_ ≫ _) ≫ SmoothNativePrincipalBundle.Realization.first P.right.toRightAction = _ ≫ SmoothNativePrincipalBundle.Realization.first P.right.toRightAction
    rw [SmoothNativePrincipalBundle.Realization.actionPair_first, Category.assoc]
    have he : map (rightAfterLeft G SG P) (rightAfterLeft_smooth G SG P) ≫ SmoothNativePrincipalBundle.Realization.first P.right.toRightAction =
        map (crossFirst G SG P) (crossFirst_smooth G SG P) ≫ act G SG P := by
      change map _ _ ≫ map _ _ = map _ _ ≫ map _ _
      rw [← map_comp, ← map_comp]
      rfl
    rw [he, ← Category.assoc, crossMap_first]
    rfl
  · change (_ ≫ _) ≫ SmoothNativePrincipalBundle.Realization.second P.right.toRightAction = _ ≫ SmoothNativePrincipalBundle.Realization.second P.right.toRightAction
    rw [SmoothNativePrincipalBundle.Realization.actionPair_second, Category.assoc]
    have he : map (rightAfterLeft G SG P) (rightAfterLeft_smooth G SG P) ≫ SmoothNativePrincipalBundle.Realization.second P.right.toRightAction =
        map (crossLast G SG P) (crossLast_smooth G SG P) := (map_comp _ _ _ _).symm
    rw [he, crossMap_last]

theorem actionMap_commute
    (hl : SmoothNativePrincipalBundle.Realization.actionMap P.right.toRightAction e h hh ≫ projection G SG P = g ≫ SmoothNativeGroupoid.Realization.source G SG)
    (hr : actionMap G SG P e g hg ≫ anchor G SG P = h ≫ SmoothNativeGroupoid.Realization.target H SH) :
    actionMap G SG P (SmoothNativePrincipalBundle.Realization.actionMap P.right.toRightAction e h hh) g hl =
      SmoothNativePrincipalBundle.Realization.actionMap P.right.toRightAction (actionMap G SG P e g hg) h hr := by
  change actionPair G SG P (SmoothNativePrincipalBundle.Realization.actionMap P.right.toRightAction e h hh) g hl ≫ act G SG P =
    SmoothNativePrincipalBundle.Realization.actionPair P.right.toRightAction (actionMap G SG P e g hg) h hr ≫ SmoothNativePrincipalBundle.Realization.act P.right.toRightAction
  rw [← crossMap_leftAfterRight G SG P e g h hg hh hl, ← crossMap_rightAfterLeft G SG P e g h hg hh hr]
  simp only [Category.assoc]
  exact congrArg (fun z => crossMap G SG P e g h hg hh ≫ z) (cross_commute G SG P)
end CrossMap

/-- Both generalized actions are derived from the represented pair and mixed domains. -/
def totalLeftAction : SheafGroupoid.Bundle.FromTotal.LeftAction
    (SmoothNativeGroupoid.Realization.operations G SG) (SmoothNativeGroupoid.Realization.operations H SH)
    (projection G SG P) (anchor G SG P)
    (SmoothNativePrincipalBundle.Realization.totalAction P.right.toRightAction) where
  act e _ _ g he := actionMap G SG P e g.map (he.trans g.source.symm)
  projection e _ _ g he := (actionMap_projection G SG P e g.map _).trans g.target
  anchor e _ _ g he := actionMap_anchor G SG P e g.map _
  act_id e := actionMap_unit G SG P e
  act_comp e _ _ _ g h he := by
    simp only [SheafGroupoid.Operations.Arrow.comp, SmoothNativeGroupoid.Realization.operations,
      SmoothNativeGroupoid.Realization.pairMap_composition]
    exact actionMap_composition G SG P e h.map g.map (he.trans g.source.symm)
      (h.source.trans g.target.symm) _ _
  natural r e _ _ g he := actionMap_natural G SG P e g.map _ r
  commute e _ _ g _ _ h hg hh := actionMap_commute G SG P e g.map h.map
    (hg.trans g.source.symm) (hh.trans h.target.symm) _ _

/-- The native bibundle gives the existing split-sheaf bibundle on the same two groupoids. -/
def toBibundle : SheafGroupoid.Bibundle (SmoothNativeGroupoid.Realization.operations G SG)
    (SmoothNativeGroupoid.Realization.operations H SH) where
  right := SmoothNativePrincipalBundle.Principal.Realization.toPrincipal P.right
  left := (totalLeftAction G SG P).toLeftAction
    (SmoothNativePrincipalBundle.Principal.Realization.unique_transport P.right)
    (SmoothNativePrincipalBundle.Principal.Realization.projection_isLocallySurjective P.right)

end SquareKit.SmoothNativeBibundle.Realization
