import Applications.Orbifolds.VerticalFamilies
import Applications.Orbifolds.AtlasProbe

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
/-! Move arbitrary additional infinitesimal parameters past the two tangent axes. -/
noncomputable section
namespace Orbifolds.VerticalFamilies
open CategoryTheory SquareKit SmoothOpenSite SmoothPresentationSite SmoothGeometricKL
open AtlasProbe SheafRelation SheafFunction
local notation "D" => PresentationGeometry.infinitesimal SmoothOpenSite.topology
local notation "Sh" => Sheaf SmoothOpenSite.topology Type
variable {X Y F : Sh}

def paths : (X ⟶ dualSheaf F) ≃ (product D X ⟶ F) where
  toFun := AtlasProbe.read
  invFun h := parameterZero X ≫ productPath X ≫ prolongMap h
  left_inv h := by
    ext U z
    let A := U.unop.unop
    have e : dualMap (inl A) ≫ nilpotentEvaluation (eps A) = 𝟙 (dual A) := by
      apply dual_ext
      · rw [← Category.assoc,dualMap_inl,Category.assoc,nilpotentEvaluation_inl,
          Category.comp_id]
      · change smoothMap (nilpotentEvaluation (eps A))
          (smoothMap (dualMap (inl A)) (eps A).val) = _
        rw [dualMap,dualLift_eps]
        exact dualLift_eps _ _ _ _
    have d := NatTrans.naturality_apply h.hom (stageMap (inl A)) z
    refine (congrArg (fun y => F.obj.map (stageMap (nilpotentEvaluation (eps A))) y)
      d).trans ?_
    change F.obj.map _ (F.obj.map (stageMap (dualMap (inl A))) _) = _
    rw [restrict_comp,e]
    exact congrArg (fun k => k (h.hom.app U z)) (F.obj.map_id _)
  right_inv h := by
    ext U z
    let A := U.unop.unop
    let t : (product D X).obj.obj (atStage (dual A)) := (eps A,X.obj.map (stageMap (inl A)) z.2)
    refine (NatTrans.naturality_apply h.hom (stageMap (nilpotentEvaluation z.1)) t).symm.trans ?_
    exact congrArg (h.hom.app U) (productEvaluationElement ((product D X).obj.elementsMk U z)).map_val

def tangents (F : Sh) : ℕ → Sh
  | 0 => F
  | n+1 => tangents (dualSheaf F) n

def expand (X F : Sh) : (n : ℕ) → (X ⟶ tangents F n) ≃ (tower X n ⟶ F)
  | 0 => Equiv.refl _
  | n+1 => (expand X (dualSheaf F) n).trans paths

def under (f : X ⟶ Y) : (n : ℕ) → tower X n ⟶ tower Y n
  | 0 => f
  | n+1 => parameterMap D (under f n)

theorem expand_natural (f : X ⟶ Y) (n : ℕ) (h : Y ⟶ tangents F n) :
    expand X F n (f ≫ h) = under f n ≫ expand Y F n h := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    change paths (expand X (dualSheaf F) n (f ≫ h)) = _
    rw [ih]
    rfl


def swap (X : Sh) : product D (product D X) ≅ product D (product D X) :=
  let k : product D (product D X) ⟶ product D (product D X) :=
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))
  ⟨k,k,rfl,rfl⟩

def skip (X : Sh) : (n : ℕ) → product D (tower X n) ≅ tower (product D X) n
  | 0 => Iso.refl _
  | n+1 => swap _ ≪≫ (DiscreteSheaf.parameterFunctor D).mapIso (skip X n)

theorem skip_zero (X : Sh) (n : ℕ) :
    parameterZero _ ≫ (skip X n).hom = under (parameterZero X) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (parameterMap D) ih

theorem skip_drop (X : Sh) (n : ℕ) :
    (skip X n).hom ≫ under (snd D X) n = snd _ _ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun k => (swap _).hom ≫ parameterMap D k) ih

theorem skip_natural (f : X ⟶ Y) (n : ℕ) :
    parameterMap D (under f n) ≫ (skip Y n).hom =
      (skip X n).hom ≫ under (parameterMap D f) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun k => (swap _).hom ≫ parameterMap D k) ih

def moveOne (n : ℕ) :
    (X ⟶ dualSheaf (tangents F n)) ≃ (tower X n ⟶ dualSheaf F) :=
  paths.trans ((expand _ _ n).trans
    (((skip X n).homCongr (Iso.refl F)).symm.trans paths.symm))

theorem moveOne_apply (n : ℕ) (h : X ⟶ dualSheaf (tangents F n)) :
    paths (moveOne n h) = (skip X n).hom ≫ expand _ _ n (paths h) := by
  simp only [moveOne,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem paths_zero (h : X ⟶ dualSheaf F) :
    parameterZero _ ≫ paths h = h ≫ dualSheafZero F := rfl

theorem moveOne_zero (n : ℕ) (h : X ⟶ dualSheaf (tangents F n)) :
    moveOne n h ≫ dualSheafZero F = expand _ _ n (h ≫ dualSheafZero _) := by
  rw [← paths_zero,moveOne_apply,← Category.assoc,skip_zero,← paths_zero,expand_natural]

def moveTwo (n : ℕ) :
    (X ⟶ dualSheaf (dualSheaf (tangents F n))) ≃ (tower X n ⟶ dualSheaf (dualSheaf F)) :=
  paths.trans ((moveOne n).trans
    (((skip X n).homCongr (Iso.refl _)).symm.trans paths.symm))

theorem moveTwo_apply (n : ℕ) (h : X ⟶ dualSheaf (dualSheaf (tangents F n))) :
    paths (moveTwo n h) = (skip X n).hom ≫ moveOne n (paths h) := by
  simp only [moveTwo,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl


theorem paths_pre (f : X ⟶ Y) (h : Y ⟶ dualSheaf F) :
    paths (f ≫ h) = parameterMap D f ≫ paths h := rfl

theorem moveOne_pre (f : X ⟶ Y) (n : ℕ) (h : Y ⟶ dualSheaf (tangents F n)) :
    moveOne n (f ≫ h) = under f n ≫ moveOne n h := by
  apply paths.injective
  rw [moveOne_apply,paths_pre,expand_natural,paths_pre,moveOne_apply,
    ← Category.assoc,← skip_natural,Category.assoc]

theorem moveTwo_tp (n : ℕ) (h : X ⟶ dualSheaf (dualSheaf (tangents F n))) :
    moveTwo n h ≫ prolongMap (dualSheafZero F) =
      moveOne n (h ≫ prolongMap (dualSheafZero _)) := by
  apply paths.injective
  change AtlasProbe.read _ = AtlasProbe.read _
  rw [read_map]
  change paths _ ≫ _ = paths _
  rw [moveTwo_apply,Category.assoc,moveOne_zero,moveOne_apply]
  exact congrArg (fun k => (skip X n).hom ≫ expand _ F n k) (read_map _ h).symm

theorem moveTwo_pt (n : ℕ) (h : X ⟶ dualSheaf (dualSheaf (tangents F n))) :
    moveTwo n h ≫ dualSheafZero (dualSheaf F) =
      moveOne n (h ≫ dualSheafZero _) := by
  rw [← paths_zero,moveTwo_apply,← Category.assoc,skip_zero,← paths_zero,moveOne_pre]

def still (h : X ⟶ F) : X ⟶ dualSheaf F := paths.symm (snd D X ≫ h)

theorem moveOne_still (n : ℕ) (h : X ⟶ tangents F n) :
    moveOne n (still h) = still (expand _ _ n h) := by
  apply paths.injective
  rw [moveOne_apply,still,still,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
    expand_natural,← Category.assoc,skip_drop]

def IsVertical (h : X ⟶ dualSheaf (dualSheaf F)) : Prop :=
  h ≫ prolongMap (dualSheafZero F) = still ((h ≫ dualSheafZero _) ≫ dualSheafZero F)

theorem moveTwo_vertical (n : ℕ) (h : X ⟶ dualSheaf (dualSheaf (tangents F n))) :
    IsVertical (moveTwo n h) ↔ IsVertical h := by
  unfold IsVertical
  rw [moveTwo_tp,moveTwo_pt,moveOne_zero,← moveOne_still,Equiv.apply_eq_iff_eq]

open ProbeTangent
theorem still_app (h : X ⟶ F) (B : Code) (z : X.obj.obj (atStage B)) :
    (still h).hom.app (atStage B) z = F.obj.map (stageMap (inl B)) (h.hom.app (atStage B) z) :=
  NatTrans.naturality_apply h.hom (stageMap (inl B)) z

theorem read_vertical (M : Code) (h : X ⟶ dualSheaf (dualSheaf (rep M))) :
    IsVertical h ↔ ∀ B z, Vertical ((represented M h).val B z) := by
  have point (B : Code) (z : X.obj.obj (atStage B)) :
      Vertical ((represented M h).val B z) ↔
        (h ≫ prolongMap (dualSheafZero (rep M))).hom.app (atStage B) z =
          (still ((h ≫ dualSheafZero _) ≫ dualSheafZero _)).hom.app (atStage B) z := by
    let a := smoothMap (h.hom.app (atStage B) z).unop
    rw [still_app]
    change Vertical (decode B a) ↔ _
    rw [Vertical,tangent_projection,outer_projection]
    let t := (smoothMap (dualMap (dualZero B))).comp a
    have eq : (dualToActual B).comp ((smoothMap (inl B)).comp
        ((smoothMap (dualZero B)).comp t)) = zero (foot ((dualToActual B).comp t)) := by
      apply arc_ext
      intro t
      let y := smoothMap (dualMap (dualZero B)) (a t)
      change dualToActual B (smoothMap (inl B) (smoothMap (dualZero B) y)) =
        TrivSqZeroExt.inl (dualToActual B y).fst
      rw [dualZero_actual]
      exact congrArg (fun k : SmoothAlgebra.Hom (Carrier B) (DualNumber (Carrier B)) =>
        k (dualToActual B y).fst) (SmoothAlgebra.Presentation.toDual_inclusion B.equations)
    rw [← eq]
    constructor
    · intro e
      apply Quiver.Hom.unop_inj
      have q := congrArg (SmoothAlgebra.Hom.comp (dualFromActual B)) e
      simp only [SmoothAlgebra.Hom.comp_assoc _ (dualToActual B) (dualFromActual B),
        dual_comparison_inverse_rev,SmoothAlgebra.Hom.ident_comp] at q
      exact q
    · intro e
      exact congrArg (fun k => (dualToActual B).comp (smoothMap (Quiver.Hom.unop k))) e
  constructor
  · intro e B z
    apply (point B z).mpr
    rw [show _ = _ from e]
  · intro e
    ext U z
    exact (point U.unop.unop z).mp (e _ _)

theorem raw_assembly (M : Code) (p : Family (Carrier M) X) (B : Code) (z : X.obj.obj (atStage B)) :
    (stages M ((represented M).symm (familyLift p))).val B z = stageSum (p.val B z) := by
  change (stages M ((stages M).symm (rotate (familyLift p)))).val B z = _
  rw [Equiv.apply_symm_apply]
  exact orient.left_inv (stageSum (p.val B z))

theorem lands (M : Code) (n : ℕ) (p : Family (Carrier M) (tower X n)) :
    IsVertical ((moveTwo n).symm ((represented M).symm (familyLift p))) := by
  rw [← moveTwo_vertical n,Equiv.apply_symm_apply,read_vertical,Equiv.apply_symm_apply]
  exact fun B z => (classify (p.val B z)).property

theorem target (M : Code) (n : ℕ) (h : X ⟶ dualSheaf (dualSheaf (tangents (rep M) n)))
    (e : IsVertical h) :
    ∃! p : Family (Carrier M) (tower X n),
      (moveTwo n).symm ((represented M).symm (familyLift p)) = h := by
  obtain ⟨p,hp,hu⟩ := unique_family _ ((read_vertical M _).mp ((moveTwo_vertical n h).mpr e))
  simp only [Equiv.symm_apply_eq]
  exact ⟨p,hp,hu⟩

end Orbifolds.VerticalFamilies
