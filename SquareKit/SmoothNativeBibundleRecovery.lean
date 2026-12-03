import SquareKit.SmoothNativeBibundleMaps
import SquareKit.SheafGroupoidLeftActionTotal

/-! Native commuting actions on actual carriers, with all smooth biequivariant maps. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothNativeBibundle.Recovery
open CategoryTheory CategoryTheory.Limits ManifoldRealization SmoothEtalePullback SmoothNativeGroupoid
open scoped Manifold ContDiff
variable {m n : ℕ} {B C O A : Type}
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace C] [ChartedSpace (Space m) C] [IsManifold (modelWithCorners m) ∞ C]
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  (G : Operations B C) [G.Laws] (SG : G.Geometry (n := m))
  {H : Operations O A} [H.Laws] {SH : H.Geometry (n := n)}


variable (P : SheafGroupoid.Bibundle (SmoothNativeGroupoid.Realization.operations G SG)
  (SmoothNativeGroupoid.Realization.operations H SH))

abbrev right := SmoothNativePrincipalBundle.Recovery.principal H SH P.right
abbrev Total := SmoothNativePrincipalBundle.Recovery.Total H SH P.right
abbrev totalIso := SmoothNativePrincipalBundle.Recovery.totalIso H SH P.right
abbrev LeftDomain := Model (right G SG P).projection_smooth SG.source_etale
abbrev first := map (n := m) (m := m) (fun z : LeftDomain G SG P => z.val.1)
  (sheets (right G SG P).projection_smooth SG.source_etale).smooth_proj
abbrev second := map (fun z : LeftDomain G SG P => z.val.2)
  (model_second_smooth (right G SG P).projection_smooth SG.source_etale)
abbrev square := model_isPullback (right G SG P).projection_smooth SG.source_etale

theorem totalIso_projection : (totalIso G SG P).hom ≫ SheafGroupoid.Bundle.projection P.right =
    map (right G SG P).projection (right G SG P).projection_smooth := by
  exact congrArg (fun f : object m (Total G SG P) ⟶ SheafRelation.product
    (object m B) (object n O) => f ≫ SheafRelation.fst _ _)
    (SmoothNativePrincipalBundle.Recovery.totalIso_display H SH P.right)

theorem totalIso_anchor : (totalIso G SG P).hom ≫ SheafGroupoid.Bundle.anchor P.right =
    map (right G SG P).anchor (right G SG P).anchor_smooth :=
  (SmoothNativePrincipalBundle.Recovery.anchor_equation H SH P.right).symm

/-- The left action domain is realized from the derived total and the actual source map. -/
def domainMap : object m (LeftDomain G SG P) ⟶ SheafGroupoid.Bundle.total (SheafGroupoid.Bundle.LeftActionDomain P.right) :=
  (SheafGroupoid.Bundle.reindex_isPullback P.right (SmoothNativeGroupoid.Realization.source G SG)).lift
    (first G SG P ≫ (totalIso G SG P).hom) (second G SG P) (by
      rw [Category.assoc, totalIso_projection]
      exact (square G SG P).w)

@[reassoc (attr := simp)] theorem domainMap_first : domainMap G SG P ≫
    SheafGroupoid.Bundle.reindexTotalMap P.right (SmoothNativeGroupoid.Realization.source G SG) =
      first G SG P ≫ (totalIso G SG P).hom :=
  (SheafGroupoid.Bundle.reindex_isPullback P.right (SmoothNativeGroupoid.Realization.source G SG)).lift_fst _ _ _
@[reassoc (attr := simp)] theorem domainMap_second : domainMap G SG P ≫
    SheafGroupoid.Bundle.projection (SheafGroupoid.Bundle.LeftActionDomain P.right) = second G SG P :=
  (SheafGroupoid.Bundle.reindex_isPullback P.right (SmoothNativeGroupoid.Realization.source G SG)).lift_snd _ _ _

abbrev actionHom : object m (LeftDomain G SG P) ⟶ object m (Total G SG P) :=
  domainMap G SG P ≫ SheafGroupoid.Bundle.leftActionTotal P.right P.left ≫ (totalIso G SG P).inv

def action : LeftDomain G SG P → Total G SG P := reconstruct (actionHom G SG P)
theorem action_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (action G SG P) :=
  reconstruct_smooth (actionHom G SG P)
theorem action_map : map (action G SG P) (action_smooth G SG P) = actionHom G SG P :=
  map_reconstruct (actionHom G SG P)

theorem action_projection (z : LeftDomain G SG P) :
    (right G SG P).projection (action G SG P z) = G.target z.val.2 := by
  have he : map ((right G SG P).projection ∘ action G SG P)
      ((right G SG P).projection_smooth.comp (action_smooth G SG P)) =
      map (G.target ∘ fun z : LeftDomain G SG P => z.val.2)
        (SG.target_etale.contMDiff.comp (model_second_smooth (right G SG P).projection_smooth SG.source_etale)) := by
    rw [map_comp (action G SG P) (right G SG P).projection (action_smooth G SG P) (right G SG P).projection_smooth,
      action_map, ← totalIso_projection, actionHom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [SheafGroupoid.Bundle.leftActionTotal_projection, ← Category.assoc, domainMap_second]
    exact (map_comp _ _ _ _).symm
  exact congrFun (map_injective _ _ he) z

theorem action_anchor (z : LeftDomain G SG P) :
    (right G SG P).anchor (action G SG P z) = (right G SG P).anchor z.val.1 := by
  have he : map ((right G SG P).anchor ∘ action G SG P)
      ((right G SG P).anchor_smooth.comp (action_smooth G SG P)) =
      map ((right G SG P).anchor ∘ fun z : LeftDomain G SG P => z.val.1)
        ((right G SG P).anchor_smooth.comp (sheets (right G SG P).projection_smooth SG.source_etale).smooth_proj) := by
    rw [map_comp (action G SG P) (right G SG P).anchor (action_smooth G SG P) (right G SG P).anchor_smooth,
      action_map, ← totalIso_anchor, actionHom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [SheafGroupoid.Bundle.leftActionTotal_anchor, ← Category.assoc]
    refine (congrArg (fun f => f ≫ SheafGroupoid.Bundle.anchor P.right) (domainMap_first G SG P)).trans ?_
    rw [Category.assoc, totalIso_anchor]
    exact (map_comp _ _ _ _).symm
  exact congrFun (map_injective _ _ he) z

def unitPair : Total G SG P → LeftDomain G SG P :=
  modelLift (right G SG P).projection_smooth SG.source_etale id
    (G.unit ∘ (right G SG P).projection)
    (fun _ => (Operations.Laws.unit_source (G := G) _).symm)

theorem unitPair_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (unitPair G SG P) :=
  modelLift_smooth _ _ _ _ _ contMDiff_id
    (SG.unit_smooth.comp (right G SG P).projection_smooth).continuous

theorem unitPair_domainMap : map (unitPair G SG P) (unitPair_smooth G SG P) ≫ domainMap G SG P =
    (totalIso G SG P).hom ≫ SheafGroupoid.Bundle.leftUnitInput P.right := by
  apply (SheafGroupoid.Bundle.reindex_isPullback P.right (SmoothNativeGroupoid.Realization.source G SG)).hom_ext
  · rw [Category.assoc, domainMap_first, ← Category.assoc]
    have h : map (unitPair G SG P) (unitPair_smooth G SG P) ≫ first G SG P = 𝟙 _ := by
      rw [first, ← map_comp, ← map_id]
      rfl
    erw [h, Category.id_comp, Category.assoc, SheafGroupoid.Bundle.leftUnitInput_first (G := SmoothNativeGroupoid.Realization.operations G SG) P.right, Category.comp_id]
  · erw [Category.assoc, domainMap_second G SG P, Category.assoc,
      SheafGroupoid.Bundle.leftUnitInput_second (G := SmoothNativeGroupoid.Realization.operations G SG) P.right, ← Category.assoc, totalIso_projection]
    change map (unitPair G SG P) (unitPair_smooth G SG P) ≫ second G SG P =
      map (right G SG P).projection (right G SG P).projection_smooth ≫ map G.unit SG.unit_smooth
    rw [second, ← map_comp, ← map_comp]
    rfl

theorem unitPair_action : map (unitPair G SG P) (unitPair_smooth G SG P) ≫ actionHom G SG P = 𝟙 _ := by
  rw [actionHom, ← Category.assoc, ← Category.assoc, unitPair_domainMap]
  have h := congrArg (fun f => (totalIso G SG P).hom ≫ f ≫ (totalIso G SG P).inv)
    (SheafGroupoid.Bundle.leftUnitInput_action P.right P.left)
  erw [Category.id_comp, Iso.hom_inv_id] at h
  simpa only [Category.assoc] using h

theorem action_unit (e : Total G SG P) :
    action G SG P ⟨(e,G.unit ((right G SG P).projection e)),
      (Operations.Laws.unit_source (G := G) _).symm⟩ = e := by
  have h : map (action G SG P ∘ unitPair G SG P)
      ((action_smooth G SG P).comp (unitPair_smooth G SG P)) = map (n := m) (m := m) (id : Total G SG P → Total G SG P) contMDiff_id := by
    rw [map_comp (unitPair G SG P) (action G SG P) (unitPair_smooth G SG P) (action_smooth G SG P), action_map, unitPair_action, map_id]
  exact congrFun (map_injective _ _ h) e

section Generalized
abbrev groupoid := SmoothNativeGroupoid.Realization.operations G SG
abbrev projectionMap := map (right G SG P).projection (right G SG P).projection_smooth
variable {X : Sheaf SmoothOpenSite.topology Type}

def input (e : X ⟶ object m (Total G SG P)) {a b : (groupoid G SG).Object X}
    (g : (groupoid G SG).Arrow a b) (he : e ≫ projectionMap G SG P = a.map) :
    X ⟶ object m (LeftDomain G SG P) :=
  (square G SG P).lift e g.map (he.trans g.source.symm)

@[reassoc (attr := simp)] theorem input_first (e : X ⟶ object m (Total G SG P))
    {a b : (groupoid G SG).Object X} (g : (groupoid G SG).Arrow a b)
    (he : e ≫ projectionMap G SG P = a.map) : input G SG P e g he ≫ first G SG P = e :=
  (square G SG P).lift_fst _ _ _

@[reassoc (attr := simp)] theorem input_second (e : X ⟶ object m (Total G SG P))
    {a b : (groupoid G SG).Object X} (g : (groupoid G SG).Arrow a b)
    (he : e ≫ projectionMap G SG P = a.map) : input G SG P e g he ≫ second G SG P = g.map :=
  (square G SG P).lift_snd _ _ _

theorem input_projection (e : X ⟶ object m (Total G SG P))
    {a b : (groupoid G SG).Object X} (_g : (groupoid G SG).Arrow a b)
    (he : e ≫ projectionMap G SG P = a.map) :
    (e ≫ (totalIso G SG P).hom) ≫ SheafGroupoid.Bundle.projection P.right = a.map := by
  rw [Category.assoc, totalIso_projection]
  exact he

theorem input_domainMap (e : X ⟶ object m (Total G SG P))
    {a b : (groupoid G SG).Object X} (g : (groupoid G SG).Arrow a b)
    (he : e ≫ projectionMap G SG P = a.map) :
    input G SG P e g he ≫ domainMap G SG P =
      SheafGroupoid.Bundle.leftInput P.right (e ≫ (totalIso G SG P).hom) g (input_projection G SG P e g he) := by
  apply (SheafGroupoid.Bundle.reindex_isPullback P.right (SmoothNativeGroupoid.Realization.source G SG)).hom_ext
  · erw [Category.assoc, domainMap_first, ← Category.assoc, input_first,
      SheafGroupoid.Bundle.leftInput_first]
  · erw [Category.assoc, domainMap_second, input_second, SheafGroupoid.Bundle.leftInput_second]

def actGeneralized (e : X ⟶ object m (Total G SG P)) {a b : (groupoid G SG).Object X}
    (g : (groupoid G SG).Arrow a b) (he : e ≫ projectionMap G SG P = a.map) :
    X ⟶ object m (Total G SG P) := input G SG P e g he ≫ actionHom G SG P

theorem actGeneralized_realization (e : X ⟶ object m (Total G SG P))
    {a b : (groupoid G SG).Object X} (g : (groupoid G SG).Arrow a b)
    (he : e ≫ projectionMap G SG P = a.map) :
    actGeneralized G SG P e g he ≫ (totalIso G SG P).hom =
      SheafGroupoid.Bundle.leftAct P.right P.left (e ≫ (totalIso G SG P).hom) g
        (input_projection G SG P e g he) := by
  unfold actGeneralized actionHom SheafGroupoid.Bundle.leftAct
  simp only [Category.assoc]
  erw [Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, input_domainMap]

theorem actGeneralized_projection (e : X ⟶ object m (Total G SG P))
    {a b : (groupoid G SG).Object X} (g : (groupoid G SG).Arrow a b)
    (he : e ≫ projectionMap G SG P = a.map) :
    actGeneralized G SG P e g he ≫ projectionMap G SG P = b.map := by
  change actGeneralized G SG P e g he ≫ map (right G SG P).projection (right G SG P).projection_smooth = _
  rw [← totalIso_projection, ← Category.assoc, actGeneralized_realization]
  exact SheafGroupoid.Bundle.leftAct_projection P.right P.left _ g _

theorem actGeneralized_comp (e : X ⟶ object m (Total G SG P))
    {a b c : (groupoid G SG).Object X} (g : (groupoid G SG).Arrow a b)
    (h : (groupoid G SG).Arrow b c) (he : e ≫ projectionMap G SG P = a.map) :
    actGeneralized G SG P e (g.comp (groupoid G SG) h) he =
      actGeneralized G SG P (actGeneralized G SG P e g he) h (actGeneralized_projection G SG P e g he) := by
  apply (cancel_mono (totalIso G SG P).hom).mp
  rw [actGeneralized_realization, actGeneralized_realization,
    SheafGroupoid.Bundle.leftAct_comp]
  exact SheafGroupoid.Bundle.leftAct_congr P.right P.left h _ _
    (actGeneralized_realization G SG P e g he).symm

abbrev anchorMap := map (right G SG P).anchor (right G SG P).anchor_smooth

theorem actGeneralized_anchor (e : X ⟶ object m (Total G SG P))
    {a b : (groupoid G SG).Object X} (g : (groupoid G SG).Arrow a b)
    (he : e ≫ projectionMap G SG P = a.map) :
    actGeneralized G SG P e g he ≫ anchorMap G SG P = e ≫ anchorMap G SG P := by
  change actGeneralized G SG P e g he ≫ map (right G SG P).anchor (right G SG P).anchor_smooth = _
  rw [← totalIso_anchor, ← Category.assoc, actGeneralized_realization]
  exact (SheafGroupoid.Bundle.leftAct_anchor P.right P.left _ g _).trans
    ((Category.assoc _ _ _).trans (congrArg (e ≫ ·) (totalIso_anchor G SG P)))

def rightGeneralized (e : X ⟶ object m (Total G SG P))
    {k l : (SmoothNativeGroupoid.Realization.operations H SH).Object X}
    (h : (SmoothNativeGroupoid.Realization.operations H SH).Arrow k l)
    (hh : e ≫ anchorMap G SG P = l.map) : X ⟶ object m (Total G SG P) :=
  SmoothNativePrincipalBundle.Realization.actionMap (right G SG P).toRightAction e h.map (hh.trans h.target.symm)

theorem rightGeneralized_projection (e : X ⟶ object m (Total G SG P))
    {k l : (SmoothNativeGroupoid.Realization.operations H SH).Object X}
    (h : (SmoothNativeGroupoid.Realization.operations H SH).Arrow k l)
    (hh : e ≫ anchorMap G SG P = l.map) :
    rightGeneralized G SG P e h hh ≫ projectionMap G SG P = e ≫ projectionMap G SG P :=
  SmoothNativePrincipalBundle.Realization.actionMap_projection (right G SG P).toRightAction e h.map (hh.trans h.target.symm)

theorem rightGeneralized_compatible (e : X ⟶ object m (Total G SG P))
    {k l : (SmoothNativeGroupoid.Realization.operations H SH).Object X}
    (_h : (SmoothNativeGroupoid.Realization.operations H SH).Arrow k l)
    (hh : e ≫ anchorMap G SG P = l.map) :
    (e ≫ (totalIso G SG P).hom) ≫ SheafGroupoid.Bundle.anchor P.right = l.map := by
  rw [Category.assoc, totalIso_anchor]
  exact hh

theorem rightGeneralized_realization (e : X ⟶ object m (Total G SG P))
    {k l : (SmoothNativeGroupoid.Realization.operations H SH).Object X}
    (h : (SmoothNativeGroupoid.Realization.operations H SH).Arrow k l)
    (hh : e ≫ anchorMap G SG P = l.map) :
    rightGeneralized G SG P e h hh ≫ (totalIso G SG P).hom =
      SheafGroupoid.Bundle.rightAct P.right (e ≫ (totalIso G SG P).hom) h (rightGeneralized_compatible G SG P e h hh) :=
  SmoothNativePrincipalBundle.Recovery.actionMap_realization H SH P.right e h.map (hh.trans h.target.symm)

theorem actGeneralized_commute (e : X ⟶ object m (Total G SG P))
    {a b : (groupoid G SG).Object X} (g : (groupoid G SG).Arrow a b)
    {k l : (SmoothNativeGroupoid.Realization.operations H SH).Object X}
    (h : (SmoothNativeGroupoid.Realization.operations H SH).Arrow k l)
    (hg : e ≫ projectionMap G SG P = a.map) (hh : e ≫ anchorMap G SG P = l.map) :
    actGeneralized G SG P (rightGeneralized G SG P e h hh) g ((rightGeneralized_projection G SG P e h hh).trans hg) =
      rightGeneralized G SG P (actGeneralized G SG P e g hg) h ((actGeneralized_anchor G SG P e g hg).trans hh) := by
  apply (cancel_mono (totalIso G SG P).hom).mp
  refine (actGeneralized_realization G SG P (rightGeneralized G SG P e h hh) g
    ((rightGeneralized_projection G SG P e h hh).trans hg)).trans ?_
  refine Eq.trans ?_ (rightGeneralized_realization G SG P (actGeneralized G SG P e g hg) h
    ((actGeneralized_anchor G SG P e g hg).trans hh)).symm
  refine (SheafGroupoid.Bundle.leftAct_congr P.right P.left g _
    ((SheafGroupoid.Bundle.rightAct_projection P.right (e ≫ (totalIso G SG P).hom) h
      (rightGeneralized_compatible G SG P e h hh)).trans (input_projection G SG P e g hg))
    (rightGeneralized_realization G SG P e h hh)).trans ?_
  refine (SheafGroupoid.Bundle.leftAct_rightAct P.right P.left (e ≫ (totalIso G SG P).hom) g h
    (input_projection G SG P e g hg) (rightGeneralized_compatible G SG P e h hh)).trans ?_
  exact SheafGroupoid.Bundle.rightAct_congr P.right h _ _ (actGeneralized_realization G SG P e g hg).symm

end Generalized
abbrev mixedAnchor : LeftDomain G SG P → B := fun q => G.target q.val.2
abbrev mixedAnchor_smooth := SG.target_etale.contMDiff.comp (model_second_smooth (right G SG P).projection_smooth SG.source_etale)
abbrev Mixed := Model (mixedAnchor_smooth G SG P) SG.source_etale
abbrev mixedFirst : Mixed G SG P → LeftDomain G SG P := fun q => q.val.1
abbrev mixedLast : Mixed G SG P → C := fun q => q.val.2
theorem mixedFirst_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (mixedFirst G SG P) :=
  (sheets (mixedAnchor_smooth G SG P) SG.source_etale).smooth_proj
abbrev mixedLast_smooth := model_second_smooth (mixedAnchor_smooth G SG P) SG.source_etale
abbrev mixedSquare := model_isPullback (mixedAnchor_smooth G SG P) SG.source_etale
abbrev mixedPoint : Mixed G SG P → Total G SG P := fun q => q.val.1.val.1
abbrev mixedMiddle : Mixed G SG P → C := fun q => q.val.1.val.2
abbrev mixedPoint_smooth := (sheets (right G SG P).projection_smooth SG.source_etale).smooth_proj.comp (mixedFirst_smooth G SG P)
abbrev mixedMiddle_smooth := (model_second_smooth (right G SG P).projection_smooth SG.source_etale).comp (mixedFirst_smooth G SG P)

def mixedArrows : Mixed G SG P → SG.Composable :=
  SmoothNativeGroupoid.Realization.lift G SG (mixedMiddle G SG P) (mixedLast G SG P) (fun q => q.property)
theorem mixedArrows_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (mixedArrows G SG P) :=
  SmoothNativeGroupoid.Realization.lift_smooth G SG _ _ (mixedMiddle_smooth G SG P) (mixedLast_smooth G SG P) _

def afterFirst : Mixed G SG P → LeftDomain G SG P :=
  modelLift (right G SG P).projection_smooth SG.source_etale (fun q => action G SG P q.val.1) (mixedLast G SG P)
    (fun q => (action_projection G SG P q.val.1).trans q.property)
theorem afterFirst_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (afterFirst G SG P) :=
  modelLift_smooth (right G SG P).projection_smooth SG.source_etale _ _ _
    ((action_smooth G SG P).comp (mixedFirst_smooth G SG P)) (mixedLast_smooth G SG P).continuous

def composeArrows : Mixed G SG P → LeftDomain G SG P :=
  modelLift (right G SG P).projection_smooth SG.source_etale (mixedPoint G SG P) (fun q => G.composition (mixedArrows G SG P q))
    (fun q => q.val.1.property.trans (Operations.Laws.comp_source (G := G) _ _ _).symm)
theorem composeArrows_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (composeArrows G SG P) :=
  modelLift_smooth (right G SG P).projection_smooth SG.source_etale _ _ _ (mixedPoint_smooth G SG P)
    (SG.composition_smooth.comp (mixedArrows_smooth G SG P)).continuous


abbrev mixedPointMap := map (mixedPoint G SG P) (mixedPoint_smooth G SG P)
abbrev mixedMiddleMap := map (mixedMiddle G SG P) (mixedMiddle_smooth G SG P)
abbrev mixedLastMap := map (mixedLast G SG P) (mixedLast_smooth G SG P)

def mixedG : (groupoid G SG).Arrow
    ⟨mixedPointMap G SG P ≫ projectionMap G SG P⟩
    ⟨mixedMiddleMap G SG P ≫ SmoothNativeGroupoid.Realization.target G SG⟩ where
  map := mixedMiddleMap G SG P
  source := by
    change map (mixedMiddle G SG P) (mixedMiddle_smooth G SG P) ≫ map G.source SG.source_etale.contMDiff =
      map (mixedPoint G SG P) (mixedPoint_smooth G SG P) ≫ map (right G SG P).projection (right G SG P).projection_smooth
    rw [← map_comp, ← map_comp]
    congr 1
    exact funext (fun q => q.val.1.property.symm)
  target := rfl

def mixedH : (groupoid G SG).Arrow
    ⟨mixedMiddleMap G SG P ≫ SmoothNativeGroupoid.Realization.target G SG⟩
    ⟨mixedLastMap G SG P ≫ SmoothNativeGroupoid.Realization.target G SG⟩ where
  map := mixedLastMap G SG P
  source := by
    change map (mixedLast G SG P) (mixedLast_smooth G SG P) ≫ map G.source SG.source_etale.contMDiff =
      map (mixedMiddle G SG P) (mixedMiddle_smooth G SG P) ≫ map G.target SG.target_etale.contMDiff
    rw [← map_comp, ← map_comp]
    congr 1
    exact funext (fun q => q.property.symm)
  target := rfl

theorem mixedFirst_input : input G SG P (mixedPointMap G SG P) (mixedG G SG P) rfl =
    map (mixedFirst G SG P) (mixedFirst_smooth G SG P) := by
  apply (square G SG P).hom_ext
  · rw [input_first]
    exact map_comp (mixedFirst G SG P) (fun q : LeftDomain G SG P => q.val.1) (mixedFirst_smooth G SG P) (sheets (right G SG P).projection_smooth SG.source_etale).smooth_proj
  · rw [input_second]
    exact map_comp (mixedFirst G SG P) (fun q : LeftDomain G SG P => q.val.2) (mixedFirst_smooth G SG P) (model_second_smooth (right G SG P).projection_smooth SG.source_etale)

theorem mixedFirst_action : actGeneralized G SG P (mixedPointMap G SG P) (mixedG G SG P) rfl =
    map (action G SG P ∘ mixedFirst G SG P) ((action_smooth G SG P).comp (mixedFirst_smooth G SG P)) := by
  rw [actGeneralized, mixedFirst_input, ← action_map]
  exact (map_comp _ _ _ _).symm

theorem mixedAfter_input : input G SG P
    (actGeneralized G SG P (mixedPointMap G SG P) (mixedG G SG P) rfl) (mixedH G SG P)
    (actGeneralized_projection G SG P (mixedPointMap G SG P) (mixedG G SG P) rfl) =
    map (afterFirst G SG P) (afterFirst_smooth G SG P) := by
  apply (square G SG P).hom_ext
  · rw [input_first, mixedFirst_action]
    exact map_comp (afterFirst G SG P) (fun q : LeftDomain G SG P => q.val.1) (afterFirst_smooth G SG P) (sheets (right G SG P).projection_smooth SG.source_etale).smooth_proj
  · rw [input_second]
    exact map_comp (afterFirst G SG P) (fun q : LeftDomain G SG P => q.val.2) (afterFirst_smooth G SG P) (model_second_smooth (right G SG P).projection_smooth SG.source_etale)

theorem mixedArrows_pair : SmoothNativeGroupoid.Realization.pairMap G SG
    (mixedMiddleMap G SG P) (mixedLastMap G SG P) (mixedH G SG P).source.symm =
    map (mixedArrows G SG P) (mixedArrows_smooth G SG P) := by
  apply (SmoothNativeGroupoid.Realization.square G SG).hom_ext
  · rw [SmoothNativeGroupoid.Realization.pairMap_first]
    exact map_comp (mixedArrows G SG P) (fun q : SG.Composable => q.val.1) (mixedArrows_smooth G SG P) (sheets SG.target_etale.contMDiff SG.source_etale).smooth_proj
  · rw [SmoothNativeGroupoid.Realization.pairMap_second]
    exact map_comp (mixedArrows G SG P) (fun q : SG.Composable => q.val.2) (mixedArrows_smooth G SG P) (model_second_smooth SG.target_etale.contMDiff SG.source_etale)

theorem mixedCompose_arrow : ((mixedG G SG P).comp (groupoid G SG) (mixedH G SG P)).map =
    map (fun q => G.composition (mixedArrows G SG P q)) (SG.composition_smooth.comp (mixedArrows_smooth G SG P)) := by
  change pullback.lift (mixedMiddleMap G SG P) (mixedLastMap G SG P) _ ≫
    SmoothNativeGroupoid.Realization.composition G SG = _
  rw [SmoothNativeGroupoid.Realization.pairMap_composition, mixedArrows_pair]
  exact (map_comp _ _ _ _).symm

theorem mixedCompose_input : input G SG P (mixedPointMap G SG P)
    ((mixedG G SG P).comp (groupoid G SG) (mixedH G SG P)) rfl =
    map (composeArrows G SG P) (composeArrows_smooth G SG P) := by
  apply (square G SG P).hom_ext
  · rw [input_first]
    exact map_comp (composeArrows G SG P) (fun q : LeftDomain G SG P => q.val.1) (composeArrows_smooth G SG P) (sheets (right G SG P).projection_smooth SG.source_etale).smooth_proj
  · rw [input_second, mixedCompose_arrow]
    exact map_comp (composeArrows G SG P) (fun q : LeftDomain G SG P => q.val.2) (composeArrows_smooth G SG P) (model_second_smooth (right G SG P).projection_smooth SG.source_etale)

theorem mixed_associativity :
    map (composeArrows G SG P) (composeArrows_smooth G SG P) ≫ actionHom G SG P =
      map (afterFirst G SG P) (afterFirst_smooth G SG P) ≫ actionHom G SG P := by
  exact (congrArg (· ≫ actionHom G SG P) (mixedCompose_input G SG P).symm).trans
    ((actGeneralized_comp G SG P (mixedPointMap G SG P) (mixedG G SG P) (mixedH G SG P) rfl).trans
      (congrArg (· ≫ actionHom G SG P) (mixedAfter_input G SG P)))

theorem action_comp (e : Total G SG P) (g h : C)
    (hgh : G.target g = G.source h) (hg : (right G SG P).projection e = G.source g) :
    action G SG P ⟨(e,G.comp g h hgh),hg.trans (Operations.Laws.comp_source (G := G) _ _ _).symm⟩ =
      action G SG P ⟨(action G SG P ⟨(e,g),hg⟩,h),(action_projection G SG P ⟨(e,g),hg⟩).trans hgh⟩ := by
  have hm : map (action G SG P ∘ composeArrows G SG P)
      ((action_smooth G SG P).comp (composeArrows_smooth G SG P)) =
      map (action G SG P ∘ afterFirst G SG P)
        ((action_smooth G SG P).comp (afterFirst_smooth G SG P)) := by
    rw [map_comp (composeArrows G SG P) (action G SG P) (composeArrows_smooth G SG P) (action_smooth G SG P),
      map_comp (afterFirst G SG P) (action G SG P) (afterFirst_smooth G SG P) (action_smooth G SG P), action_map]
    exact mixed_associativity G SG P
  exact congrFun (map_injective _ _ hm) (⟨(⟨(e,g),hg⟩,h),hgh⟩ : Mixed G SG P)

abbrev crossAnchor : LeftDomain G SG P → O := fun q => (right G SG P).anchor q.val.1
abbrev crossAnchor_smooth := (right G SG P).anchor_smooth.comp
  (sheets (right G SG P).projection_smooth SG.source_etale).smooth_proj
abbrev Cross := Model (crossAnchor_smooth G SG P) SH.target_etale
abbrev crossFirst : Cross G SG P → LeftDomain G SG P := fun q => q.val.1
abbrev crossLast : Cross G SG P → A := fun q => q.val.2
theorem crossFirst_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (crossFirst G SG P) :=
  (sheets (crossAnchor_smooth G SG P) SH.target_etale).smooth_proj
abbrev crossLast_smooth := model_second_smooth (crossAnchor_smooth G SG P) SH.target_etale
abbrev crossSquare := model_isPullback (crossAnchor_smooth G SG P) SH.target_etale
abbrev crossPoint : Cross G SG P → Total G SG P := fun q => q.val.1.val.1
abbrev crossMiddle : Cross G SG P → C := fun q => q.val.1.val.2
abbrev crossPoint_smooth := (sheets (right G SG P).projection_smooth SG.source_etale).smooth_proj.comp
  (crossFirst_smooth G SG P)
abbrev crossMiddle_smooth := (model_second_smooth (right G SG P).projection_smooth SG.source_etale).comp
  (crossFirst_smooth G SG P)

abbrev rightPair : Cross G SG P → SmoothNativePrincipalBundle.Realization.ActionDomain (right G SG P).toRightAction :=
  modelLift (right G SG P).anchor_smooth SH.target_etale (crossPoint G SG P) (crossLast G SG P) (fun q => q.property)
theorem rightPair_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (rightPair G SG P) :=
  modelLift_smooth _ _ _ _ _ (crossPoint_smooth G SG P) (crossLast_smooth G SG P).continuous

def leftAfterRight : Cross G SG P → LeftDomain G SG P :=
  modelLift (right G SG P).projection_smooth SG.source_etale
    (fun q => (right G SG P).act (rightPair G SG P q)) (crossMiddle G SG P)
    (fun q => ((right G SG P).invariant (rightPair G SG P q)).trans q.val.1.property)
theorem leftAfterRight_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (leftAfterRight G SG P) :=
  modelLift_smooth _ _ _ _ _ ((right G SG P).act_smooth.comp (rightPair_smooth G SG P))
    (crossMiddle_smooth G SG P).continuous

def rightAfterLeft : Cross G SG P → SmoothNativePrincipalBundle.Realization.ActionDomain (right G SG P).toRightAction :=
  modelLift (right G SG P).anchor_smooth SH.target_etale (fun q => action G SG P q.val.1) (crossLast G SG P)
    (fun q => (action_anchor G SG P q.val.1).trans q.property)
theorem rightAfterLeft_smooth : ContMDiff (modelWithCorners m) (modelWithCorners m) ∞ (rightAfterLeft G SG P) :=
  modelLift_smooth _ _ _ _ _ ((action_smooth G SG P).comp (crossFirst_smooth G SG P))
    (crossLast_smooth G SG P).continuous


abbrev crossPointMap := map (crossPoint G SG P) (crossPoint_smooth G SG P)
abbrev crossMiddleMap := map (crossMiddle G SG P) (crossMiddle_smooth G SG P)
abbrev crossLastMap := map (crossLast G SG P) (crossLast_smooth G SG P)

def crossG : (groupoid G SG).Arrow
    ⟨crossPointMap G SG P ≫ projectionMap G SG P⟩
    ⟨crossMiddleMap G SG P ≫ SmoothNativeGroupoid.Realization.target G SG⟩ where
  map := crossMiddleMap G SG P
  source := by
    change map (crossMiddle G SG P) (crossMiddle_smooth G SG P) ≫ map G.source SG.source_etale.contMDiff =
      map (crossPoint G SG P) (crossPoint_smooth G SG P) ≫ map (right G SG P).projection (right G SG P).projection_smooth
    rw [← map_comp, ← map_comp]
    congr 1
    exact funext (fun q => q.val.1.property.symm)
  target := rfl

def crossH : (SmoothNativeGroupoid.Realization.operations H SH).Arrow
    ⟨crossLastMap G SG P ≫ SmoothNativeGroupoid.Realization.source H SH⟩
    ⟨crossPointMap G SG P ≫ anchorMap G SG P⟩ where
  map := crossLastMap G SG P
  source := rfl
  target := by
    change map (crossLast G SG P) (crossLast_smooth G SG P) ≫ map H.target SH.target_etale.contMDiff =
      map (crossPoint G SG P) (crossPoint_smooth G SG P) ≫ map (right G SG P).anchor (right G SG P).anchor_smooth
    rw [← map_comp, ← map_comp]
    congr 1
    exact funext (fun q => q.property.symm)

theorem crossLeft_input : input G SG P (crossPointMap G SG P) (crossG G SG P) rfl =
    map (crossFirst G SG P) (crossFirst_smooth G SG P) := by
  apply (square G SG P).hom_ext
  · rw [input_first]
    exact map_comp (crossFirst G SG P) (fun q : LeftDomain G SG P => q.val.1)
      (crossFirst_smooth G SG P) (sheets (right G SG P).projection_smooth SG.source_etale).smooth_proj
  · rw [input_second]
    exact map_comp (crossFirst G SG P) (fun q : LeftDomain G SG P => q.val.2)
      (crossFirst_smooth G SG P) (model_second_smooth (right G SG P).projection_smooth SG.source_etale)

theorem crossLeft_action : actGeneralized G SG P (crossPointMap G SG P) (crossG G SG P) rfl =
    map (action G SG P ∘ crossFirst G SG P) ((action_smooth G SG P).comp (crossFirst_smooth G SG P)) := by
  rw [actGeneralized, crossLeft_input, ← action_map]
  exact (map_comp _ _ _ _).symm

theorem crossRight_input : SmoothNativePrincipalBundle.Realization.actionPair (right G SG P).toRightAction
    (crossPointMap G SG P) (crossLastMap G SG P) (crossH G SG P).target.symm =
    map (rightPair G SG P) (rightPair_smooth G SG P) := by
  apply (SmoothNativePrincipalBundle.Realization.square (right G SG P).toRightAction).hom_ext
  · rw [SmoothNativePrincipalBundle.Realization.actionPair_first]
    exact map_comp (rightPair G SG P)
      (fun q : SmoothNativePrincipalBundle.Realization.ActionDomain (right G SG P).toRightAction => q.val.1)
      (rightPair_smooth G SG P) (sheets (right G SG P).anchor_smooth SH.target_etale).smooth_proj
  · rw [SmoothNativePrincipalBundle.Realization.actionPair_second]
    exact map_comp (rightPair G SG P)
      (fun q : SmoothNativePrincipalBundle.Realization.ActionDomain (right G SG P).toRightAction => q.val.2)
      (rightPair_smooth G SG P) (model_second_smooth (right G SG P).anchor_smooth SH.target_etale)

theorem crossRight_action : rightGeneralized G SG P (crossPointMap G SG P) (crossH G SG P) rfl =
    map ((right G SG P).act ∘ rightPair G SG P) ((right G SG P).act_smooth.comp (rightPair_smooth G SG P)) := by
  change SmoothNativePrincipalBundle.Realization.actionPair (right G SG P).toRightAction
    (crossPointMap G SG P) (crossLastMap G SG P) _ ≫ map (right G SG P).act (right G SG P).act_smooth = _
  rw [crossRight_input]
  exact (map_comp _ _ _ _).symm

theorem crossAfterRight_input : input G SG P
    (rightGeneralized G SG P (crossPointMap G SG P) (crossH G SG P) rfl) (crossG G SG P)
    (rightGeneralized_projection G SG P (crossPointMap G SG P) (crossH G SG P) rfl) =
    map (leftAfterRight G SG P) (leftAfterRight_smooth G SG P) := by
  apply (square G SG P).hom_ext
  · rw [input_first, crossRight_action]
    exact map_comp (leftAfterRight G SG P) (fun q : LeftDomain G SG P => q.val.1)
      (leftAfterRight_smooth G SG P) (sheets (right G SG P).projection_smooth SG.source_etale).smooth_proj
  · rw [input_second]
    exact map_comp (leftAfterRight G SG P) (fun q : LeftDomain G SG P => q.val.2)
      (leftAfterRight_smooth G SG P) (model_second_smooth (right G SG P).projection_smooth SG.source_etale)

theorem crossAfterLeft_input : SmoothNativePrincipalBundle.Realization.actionPair (right G SG P).toRightAction
    (actGeneralized G SG P (crossPointMap G SG P) (crossG G SG P) rfl) (crossLastMap G SG P)
    ((actGeneralized_anchor G SG P (crossPointMap G SG P) (crossG G SG P) rfl).trans (crossH G SG P).target.symm) =
    map (rightAfterLeft G SG P) (rightAfterLeft_smooth G SG P) := by
  apply (SmoothNativePrincipalBundle.Realization.square (right G SG P).toRightAction).hom_ext
  · rw [SmoothNativePrincipalBundle.Realization.actionPair_first, crossLeft_action]
    exact map_comp (rightAfterLeft G SG P)
      (fun q : SmoothNativePrincipalBundle.Realization.ActionDomain (right G SG P).toRightAction => q.val.1)
      (rightAfterLeft_smooth G SG P) (sheets (right G SG P).anchor_smooth SH.target_etale).smooth_proj
  · rw [SmoothNativePrincipalBundle.Realization.actionPair_second]
    exact map_comp (rightAfterLeft G SG P)
      (fun q : SmoothNativePrincipalBundle.Realization.ActionDomain (right G SG P).toRightAction => q.val.2)
      (rightAfterLeft_smooth G SG P) (model_second_smooth (right G SG P).anchor_smooth SH.target_etale)

theorem cross_commute : map (leftAfterRight G SG P) (leftAfterRight_smooth G SG P) ≫ actionHom G SG P =
    map (rightAfterLeft G SG P) (rightAfterLeft_smooth G SG P) ≫ map (right G SG P).act (right G SG P).act_smooth := by
  refine (congrArg (· ≫ actionHom G SG P) (crossAfterRight_input G SG P).symm).trans ?_
  refine (actGeneralized_commute G SG P (crossPointMap G SG P) (crossG G SG P) (crossH G SG P) rfl rfl).trans ?_
  exact congrArg (· ≫ map (right G SG P).act (right G SG P).act_smooth) (crossAfterLeft_input G SG P)

theorem action_commute (e : Total G SG P) (g : C) (h : A)
    (hg : (right G SG P).projection e = G.source g) (hh : (right G SG P).anchor e = H.target h) :
    action G SG P ⟨((right G SG P).act ⟨(e,h),hh⟩,g),((right G SG P).invariant ⟨(e,h),hh⟩).trans hg⟩ =
      (right G SG P).act ⟨(action G SG P ⟨(e,g),hg⟩,h),(action_anchor G SG P ⟨(e,g),hg⟩).trans hh⟩ := by
  have hm : map (action G SG P ∘ leftAfterRight G SG P)
      ((action_smooth G SG P).comp (leftAfterRight_smooth G SG P)) =
      map ((right G SG P).act ∘ rightAfterLeft G SG P)
        ((right G SG P).act_smooth.comp (rightAfterLeft_smooth G SG P)) := by
    rw [map_comp (leftAfterRight G SG P) (action G SG P) (leftAfterRight_smooth G SG P) (action_smooth G SG P),
      map_comp (rightAfterLeft G SG P) (right G SG P).act (rightAfterLeft_smooth G SG P) (right G SG P).act_smooth, action_map]
    exact cross_commute G SG P
  exact congrFun (map_injective _ _ hm) (⟨(⟨(e,g),hg⟩,h),hh⟩ : Cross G SG P)

/-- The smooth left action is reconstructed from the original action at every parameter sheaf. -/
def leftAction : LeftAction G SG (right G SG P).toRightAction where
  act := action G SG P
  smooth := action_smooth G SG P
  projection := action_projection G SG P
  anchor := action_anchor G SG P
  unit := action_unit G SG P
  comp := action_comp G SG P
  commute := action_commute G SG P

/-- A native bibundle recovered from arbitrary represented-base split bibundle data. -/
def bibundle : Bibundle (E := Total G SG P) G SG H SH where
  right := right G SG P
  left := leftAction G SG P

abbrev realized := Realization.toBibundle G SG (bibundle G SG P)

theorem realization_act {X : Sheaf SmoothOpenSite.topology Type}
    (e : X ⟶ object m (Total G SG P)) {a b : (groupoid G SG).Object X}
    (g : (groupoid G SG).Arrow a b) (he : e ≫ projectionMap G SG P = a.map) :
    (Realization.totalLeftAction G SG (bibundle G SG P)).act e g he = actGeneralized G SG P e g he := by
  change Realization.actionPair G SG (bibundle G SG P) e g.map _ ≫ map (action G SG P) (action_smooth G SG P) = _
  rw [action_map]
  rfl

abbrev counitFamily := SmoothNativePrincipalBundle.Recovery.counitFamily H SH P.right

theorem counitFamily_section {U : SmoothPresentationSite.Siteᵒᵖ} (x : (groupoid G SG).Section U)
    (k : (SmoothNativeGroupoid.Realization.operations H SH).Section U)
    (z : SheafGroupoid.Bundle.Fiber (SmoothNativeGroupoid.Realization.operations H SH) (groupoid G SG).objects
      (realized G SG P).right.family (SheafGroupoid.Bundle.atSection x) k) :
    (totalIso G SG P).hom.hom.app U z.val =
      ⟨(x.val,k.val),(counitFamily G SG P).app (SheafGroupoid.Bundle.point
        (SmoothNativeGroupoid.Realization.operations H SH) (groupoid G SG).objects
        (SheafGroupoid.Bundle.atSection x) k) z⟩ := by
  have h := congrArg (fun f : SheafGroupoid.Bundle.total (realized G SG P).right ⟶ SheafGroupoid.Bundle.total P.right =>
    f.hom.app U ⟨(x.val,k.val),z⟩) (SmoothNativePrincipalBundle.Recovery.counitFamily_total H SH P.right)
  exact h.symm

theorem counit_left {U : SmoothPresentationSite.Siteᵒᵖ} {x y : (groupoid G SG).Section U}
    (g : x ⟶ y) (k : (SmoothNativeGroupoid.Realization.operations H SH).Section U)
    (z : SheafGroupoid.Bundle.Fiber (SmoothNativeGroupoid.Realization.operations H SH) (groupoid G SG).objects
      (realized G SG P).right.family (SheafGroupoid.Bundle.atSection x) k) :
    (counitFamily G SG P).app (SheafGroupoid.Bundle.point _ _ (SheafGroupoid.Bundle.atSection y) k)
      ((realized G SG P).left.act g k z) =
      P.left.act g k ((counitFamily G SG P).app
        (SheafGroupoid.Bundle.point _ _ (SheafGroupoid.Bundle.atSection x) k) z) := by
  let e := SheafGroupoid.Bundle.FromTotal.fiberEquiv (SmoothNativeGroupoid.Realization.operations H SH)
    (projectionMap G SG P) (anchorMap G SG P) (SheafGroupoid.Bundle.atSection x) k z
  have hv : ((realized G SG P).left.act g k z).val =
      SheafGroupoid.sectionEquiv (actGeneralized G SG P e.val g e.property.1) := by
    change SheafGroupoid.sectionEquiv ((Realization.totalLeftAction G SG (bibundle G SG P)).act e.val g e.property.1) = _
    exact congrArg SheafGroupoid.sectionEquiv (realization_act G SG P e.val g e.property.1)
  have hz : SheafGroupoid.sectionEquiv (e.val ≫ (totalIso G SG P).hom) =
      ⟨(x.val,k.val),(counitFamily G SG P).app
        (SheafGroupoid.Bundle.point _ _ (SheafGroupoid.Bundle.atSection x) k) z⟩ := by
    rw [SheafGroupoid.sectionEquiv_comp]
    change (totalIso G SG P).hom.hom.app U (SheafGroupoid.sectionEquiv (SheafGroupoid.sectionEquiv.symm z.val)) = _
    rw [Equiv.apply_symm_apply]
    exact counitFamily_section G SG P x k z
  have hs : (totalIso G SG P).hom.hom.app U ((realized G SG P).left.act g k z).val =
      ⟨(y.val,k.val),P.left.act g k ((counitFamily G SG P).app
        (SheafGroupoid.Bundle.point _ _ (SheafGroupoid.Bundle.atSection x) k) z)⟩ := by
    rw [hv, ← SheafGroupoid.sectionEquiv_comp, actGeneralized_realization]
    exact SheafGroupoid.Bundle.leftAct_section P.right P.left g k _ _ _ hz
  have he := (counitFamily_section G SG P y k ((realized G SG P).left.act g k z)).symm.trans hs
  exact eq_of_heq (Sigma.mk.inj_iff.mp he).2

/-- The original right-principal counit also preserves the reconstructed left action. -/
def counitMap : SheafGroupoid.Bibundle.Map (realized G SG P) P where
  toMap := SmoothNativePrincipalBundle.Recovery.counitMap H SH P.right
  left_equivariant := counit_left G SG P

def counitIso : realized G SG P ≅ P := asIso (counitMap G SG P)

section RecoveryMaps
variable {P} {Q T : SheafGroupoid.Bibundle (groupoid G SG) (SmoothNativeGroupoid.Realization.operations H SH)}

/-- Recover every bundle map by the proved full Hom comparison and structured counit. -/
def recoverMap (k : SheafGroupoid.Bibundle.Map P Q) : Map (bibundle G SG P) (bibundle G SG Q) :=
  Map.Realization.fromSheafMap G SG ((counitIso G SG P).hom ≫ k ≫ (counitIso G SG Q).inv)

@[simp] theorem recoverMap_realization (k : SheafGroupoid.Bibundle.Map P Q) :
    Map.Realization.toSheafMap G SG (recoverMap G SG k) =
      (counitIso G SG P).hom ≫ k ≫ (counitIso G SG Q).inv :=
  Map.Realization.toSheafMap_fromSheafMap G SG _

theorem counit_natural (k : SheafGroupoid.Bibundle.Map P Q) :
    Map.Realization.toSheafMap G SG (recoverMap G SG k) ≫ (counitIso G SG Q).hom =
      (counitIso G SG P).hom ≫ k := by
  rw [recoverMap_realization]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[simp] theorem recoverMap_ident : recoverMap G SG (𝟙 P) = Map.ident (bibundle G SG P) := by
  apply (Map.Realization.homEquiv G SG (P := bibundle G SG P) (Q := bibundle G SG P)).injective
  change Map.Realization.toSheafMap G SG _ = Map.Realization.toSheafMap G SG _
  rw [recoverMap_realization, Map.Realization.toSheafMap_ident]
  simp
  rfl

@[simp] theorem recoverMap_comp (k : SheafGroupoid.Bibundle.Map P Q) (l : SheafGroupoid.Bibundle.Map Q T) :
    recoverMap G SG (k.comp l) = (recoverMap G SG k).comp (recoverMap G SG l) := by
  apply (Map.Realization.homEquiv G SG (P := bibundle G SG P) (Q := bibundle G SG T)).injective
  change Map.Realization.toSheafMap G SG _ = Map.Realization.toSheafMap G SG _
  rw [Map.Realization.toSheafMap_comp, recoverMap_realization, recoverMap_realization, recoverMap_realization]
  change (counitIso G SG P).hom ≫ ((k : P ⟶ Q) ≫ (l : Q ⟶ T)) ≫ (counitIso G SG T).inv =
    ((counitIso G SG P).hom ≫ k ≫ (counitIso G SG Q).inv) ≫
    ((counitIso G SG Q).hom ≫ l ≫ (counitIso G SG T).inv)
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
end RecoveryMaps

end SquareKit.SmoothNativeBibundle.Recovery

namespace SquareKit.SmoothNativeBibundle.Comparison
open CategoryTheory ManifoldRealization SmoothNativeGroupoid
open scoped Manifold ContDiff
variable {m n : ℕ} {B C O A E F : Type}
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace C] [ChartedSpace (Space m) C] [IsManifold (modelWithCorners m) ∞ C]
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  [TopologicalSpace E] [ChartedSpace (Space m) E] [IsManifold (modelWithCorners m) ∞ E]
  [TopologicalSpace F] [ChartedSpace (Space m) F] [IsManifold (modelWithCorners m) ∞ F]
  (G : Operations B C) [G.Laws] (SG : G.Geometry (n := m))
  {H : Operations O A} [H.Laws] {SH : H.Geometry (n := n)}
  (P : Bibundle (E := E) G SG H SH)

abbrev recovered := Recovery.bibundle G SG (Realization.toBibundle G SG P)

/-- Full faithfulness lifts the structured counit to an actual smooth native map. -/
def unitInverse : Map (recovered G SG P) P :=
  Map.Realization.fromSheafMap G SG (Recovery.counitMap G SG (Realization.toBibundle G SG P))

/-- The native recovery comparison, with smooth inverse and equivariance derived. -/
def unit : Map P (recovered G SG P) := (unitInverse G SG P).inverse

@[simp] theorem unitInverse_realization : Map.Realization.toSheafMap G SG (unitInverse G SG P) =
    (Recovery.counitIso G SG (Realization.toBibundle G SG P)).hom :=
  Map.Realization.toSheafMap_fromSheafMap G SG _

@[simp] theorem unit_realization : Map.Realization.toSheafMap G SG (unit G SG P) =
    (Recovery.counitIso G SG (Realization.toBibundle G SG P)).inv := by
  apply (cancel_mono (Recovery.counitIso G SG (Realization.toBibundle G SG P)).hom).mp
  rw [Iso.inv_hom_id, ← unitInverse_realization]
  change (Map.Realization.toSheafMap G SG (unit G SG P)).comp
    (Map.Realization.toSheafMap G SG (unitInverse G SG P)) = _
  rw [← Map.Realization.toSheafMap_comp]
  change Map.Realization.toSheafMap G SG ((unitInverse G SG P).inverse.comp (unitInverse G SG P)) = _
  rw [Map.inverse_comp, Map.Realization.toSheafMap_ident]
  rfl

@[simp] theorem unit_inverse : (unit G SG P).comp (unitInverse G SG P) = Map.ident P :=
  Map.inverse_comp _
@[simp] theorem inverse_unit : (unitInverse G SG P).comp (unit G SG P) = Map.ident (recovered G SG P) :=
  Map.comp_inverse _

variable {P} {Q : Bibundle (E := F) G SG H SH}

theorem unit_natural (f : Map P Q) : f.comp (unit G SG Q) =
    (unit G SG P).comp (Recovery.recoverMap G SG (Map.Realization.toSheafMap G SG f)) := by
  apply (Map.Realization.homEquiv G SG (P := P) (Q := recovered G SG Q)).injective
  change Map.Realization.toSheafMap G SG _ = Map.Realization.toSheafMap G SG _
  rw [Map.Realization.toSheafMap_comp, Map.Realization.toSheafMap_comp,
    unit_realization, unit_realization, Recovery.recoverMap_realization]
  change (Map.Realization.toSheafMap G SG f : Realization.toBibundle G SG P ⟶
      Realization.toBibundle G SG Q) ≫
      (Recovery.counitIso G SG (Realization.toBibundle G SG Q)).inv =
    (Recovery.counitIso G SG (Realization.toBibundle G SG P)).inv ≫
      ((Recovery.counitIso G SG (Realization.toBibundle G SG P)).hom ≫
        Map.Realization.toSheafMap G SG f ≫ (Recovery.counitIso G SG (Realization.toBibundle G SG Q)).inv)
  simp only [Iso.inv_hom_id_assoc]

/-- The first triangle holds as an equality of structured sheaf-bundle maps. -/
theorem unit_counit : Map.Realization.toSheafMap G SG (unit G SG P) ≫
    (Recovery.counitIso G SG (Realization.toBibundle G SG P)).hom = 𝟙 _ := by
  rw [unit_realization, Iso.inv_hom_id]

/-- The second triangle holds as an equality of actual smooth equivariant maps. -/
theorem counit_unit
    (T : SheafGroupoid.Bibundle (SmoothNativeGroupoid.Realization.operations G SG) (SmoothNativeGroupoid.Realization.operations H SH)) :
    (unit G SG (Recovery.bibundle G SG T)).comp (Recovery.recoverMap G SG (Recovery.counitMap G SG T)) =
      Map.ident (Recovery.bibundle G SG T) := by
  apply (Map.Realization.homEquiv G SG (P := Recovery.bibundle G SG T) (Q := Recovery.bibundle G SG T)).injective
  change Map.Realization.toSheafMap G SG _ = Map.Realization.toSheafMap G SG _
  rw [Map.Realization.toSheafMap_comp, unit_realization,
    Recovery.recoverMap_realization, Map.Realization.toSheafMap_ident]
  change (Recovery.counitIso G SG (Realization.toBibundle G SG (Recovery.bibundle G SG T))).inv ≫
    ((Recovery.counitIso G SG (Realization.toBibundle G SG (Recovery.bibundle G SG T))).hom ≫
      (Recovery.counitIso G SG T).hom ≫ (Recovery.counitIso G SG T).inv) = 𝟙 _
  simp only [Iso.inv_hom_id_assoc, Iso.hom_inv_id]

end SquareKit.SmoothNativeBibundle.Comparison
