import Mathlib.CategoryTheory.Limits.FullSubcategory
import Applications.Orbifolds.TangentIteration
import Mathlib.CategoryTheory.Adjunction.Limits

/-! A full limit-closed class of smooth sheaves stable under dual extension. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Orbifolds.ProbeLimits
open CategoryTheory Limits SquareKit SmoothOpenSite SmoothPresentationSite
open SheafFunction SheafRelation VerticalFamilies AtlasProbe ProbeTangent
local notation "Sh" => Sheaf SmoothOpenSite.topology Type
local notation "D" => PresentationGeometry.infinitesimal SmoothOpenSite.topology
variable {X Y F : Sh}

def extend : Sh ⥤ Sh where
  obj := dualSheaf
  map := prolongMap
  map_id _ := rfl
  map_comp _ _ := rfl

def thicken : Sh ⥤ Sh where
  obj := product D
  map := parameterMap D
  map_id _ := rfl
  map_comp _ _ := rfl

def adjunction : thicken ⊣ extend :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun _ _ => paths.symm
    homEquiv_naturality_left_symm := fun _ _ => rfl
    homEquiv_naturality_right := by
      intro A B C f g
      apply paths.injective
      refine (paths.apply_symm_apply (f ≫ g)).trans ?_
      exact ((read_map g (paths.symm f)).trans
        (congrArg (fun h => h ≫ g) (paths.apply_symm_apply f))).symm }

instance : extend.IsRightAdjoint := ⟨thicken,⟨adjunction⟩⟩

def Exact (f : X ⟶ Y) (M : Sh) : Prop :=
  Function.Bijective (fun h : Y ⟶ M => f ≫ h)

theorem exact_extend (f : X ⟶ Y) (e : Exact (parameterMap D f) F) :
    Exact f (dualSheaf F) := by
  constructor
  · intro a b h
    apply paths.injective
    apply e.1
    dsimp only at h ⊢
    rw [← paths_pre,← paths_pre,h]
  · intro a
    obtain ⟨b,hb⟩ := e.2 (paths a)
    exact ⟨paths.symm b,paths.injective (by rw [paths_pre,Equiv.apply_symm_apply]; exact hb)⟩

def Test (f : X ⟶ Y) : Prop := ∀ n M, Exact (under f n) (rep M)

def Admitted : ObjectProperty Sh := fun F =>
  ∀ ⦃X Y : Sh⦄ (f : X ⟶ Y), Test f → ∀ n, Exact (under f n) F

theorem presented (M : Code) : Admitted (rep M) :=
  fun _ _ _ h n => h n M

theorem tangent (h : Admitted F) : Admitted (dualSheaf F) :=
  fun _ _ f t n => exact_extend _ (h f t (n+1))

abbrev Ambient := ObjectProperty.FullSubcategory Admitted

variable {J : Type} [SmallCategory J] {K : J ⥤ Sh} {c : Cone K}

theorem closed (hc : IsLimit c) (h : ∀ j, Admitted (K.obj j)) : Admitted c.pt := by
  intro X Y f t n
  have e (j) := h j f t n
  constructor
  · intro a b eq
    apply hc.hom_ext
    intro j
    apply (e j).1
    dsimp only at eq ⊢
    rw [← Category.assoc,← Category.assoc,eq]
  · intro a
    choose b hb using fun j => (e j).2 (a ≫ c.π.app j)
    dsimp only at hb
    let s : Cone K := { pt := tower Y n, π := {
      app := b
      naturality := by
        intro i j g
        change 𝟙 (tower Y n) ≫ b j = b i ≫ K.map g
        rw [Category.id_comp]
        apply (e j).1
        dsimp only
        rw [← Category.assoc,hb,hb,Category.assoc,c.w] } }
    refine ⟨hc.lift s,hc.hom_ext (fun j => ?_)⟩
    rw [Category.assoc,hc.fac]
    exact hb j


def tangentFunctor : Ambient ⥤ Ambient :=
  ObjectProperty.lift Admitted ((ObjectProperty.ι Admitted) ⋙ extend)
    (fun M => tangent M.property)

def iterate : ℕ → Sh ⥤ Sh
  | 0 => 𝟭 _
  | n+1 => extend ⋙ iterate n

instance iterate_preserves (n : ℕ) : PreservesLimitsOfSize.{0,0} (iterate n) := by
  induction n with
  | zero => unfold iterate; infer_instance
  | succ n ih => rw [iterate]; infer_instance

def preserve (hc : IsLimit c) (n : ℕ) : IsLimit ((iterate n).mapCone c) :=
  isLimitOfPreserves _ hc

theorem fiber_pair (h : Admitted F) :
    Admitted (pullback (dualSheafZero F) (dualSheafZero F)) := by
  apply closed (pullbackIsPullback _ _)
  rintro (_ | _ | _)
  · exact h
  · exact tangent h
  · exact tangent h


abbrev axes (F : Sh) (n : ℕ) :=
  WidePullbackShape.wideCospan F (fun _ : Fin n => dualSheaf F) (fun _ => dualSheafZero F)

theorem fiber_power (h : Admitted F) (n : ℕ) : Admitted (limit (axes F n)) := by
  apply closed (limit.isLimit _)
  rintro (_ | i)
  · exact h
  · exact tangent h

def stationary (F : Sh) : dualSheaf (dualSheaf F) ⟶ dualSheaf F :=
  still (dualSheafZero _ ≫ dualSheafZero F)

theorem stationary_comp (h : X ⟶ dualSheaf (dualSheaf F)) :
    h ≫ stationary F = still ((h ≫ dualSheafZero _) ≫ dualSheafZero F) := by
  apply paths.injective
  rw [paths_pre,stationary,still,still,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

abbrev verticalObject (F : Sh) := equalizer (prolongMap (dualSheafZero F)) (stationary F)

theorem vertical_closed (h : Admitted F) : Admitted (verticalObject F) := by
  apply closed (equalizerIsEqualizer _ _)
  rintro (_ | _)
  · exact tangent (tangent h)
  · exact tangent h

def verticalMaps (X F : Sh) :
    (X ⟶ verticalObject F) ≃ {h : X ⟶ dualSheaf (dualSheaf F) // IsVertical h} where
  toFun g := ⟨g ≫ equalizer.ι _ _,by
    rw [IsVertical,← stationary_comp,Category.assoc,Category.assoc,equalizer.condition]⟩
  invFun h := equalizer.lift h.val (by rw [stationary_comp]; exact h.property)
  left_inv g := (cancel_mono (equalizer.ι _ _)).mp (equalizer.lift_ι _ _)
  right_inv h := Subtype.ext (equalizer.lift_ι _ _)

theorem classified (M : Code) (n : ℕ) (a : X ⟶ verticalObject (tangents (rep M) n)) :
    ∃! p : Family (Carrier M) (tower X n),
      (moveTwo n).symm ((represented M).symm (familyLift p)) =
        ((verticalMaps _ _) a).val :=
  target M n _ ((verticalMaps _ _) a).property


instance closedShape : Admitted.IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro M ⟨p⟩
    exact closed p.isLimit p.prop_diag_obj

instance tangent_preserves : PreservesLimitsOfShape J tangentFunctor := by
  let i := ObjectProperty.ι Admitted
  have : PreservesLimitsOfShape J (tangentFunctor ⋙ i) :=
    inferInstanceAs (PreservesLimitsOfShape J (i ⋙ extend))
  exact preservesLimitsOfShape_of_reflects_of_preserves tangentFunctor i

def power : ℕ → Ambient ⥤ Ambient
  | 0 => 𝟭 _
  | n+1 => tangentFunctor ⋙ power n

instance power_preserves (n : ℕ) : PreservesLimitsOfShape J (power n) := by
  induction n with
  | zero => unfold power; infer_instance
  | succ n ih => rw [power]; infer_instance

open SmoothGeometricKL SmoothAlgebra
attribute [local instance] DualExtension.smoothStructure

variable (M : Code)

abbrev pairObject := pullback (dualSheafZero (rep M)) (dualSheafZero (rep M))

def atArc (B : Code) : (M ⟶ dual B) ≃ Arc (Carrier M) (Carrier B) where
  toFun h := Hom.comp (dualToActual B) h
  invFun h := Hom.comp (dualFromActual B) h
  left_inv h := by
    change Hom.comp (dualFromActual B) (Hom.comp (dualToActual B) h) = h
    rw [Hom.comp_assoc,dual_comparison_inverse_rev,Hom.ident_comp]
  right_inv h := by
    change Hom.comp (dualToActual B) (Hom.comp (dualFromActual B) h) = h
    rw [Hom.comp_assoc,dual_comparison_inverse,Hom.ident_comp]

def column (u : X ⟶ dualSheaf (rep M)) (B : Code) (z : X.obj.obj (atStage B)) :=
  atArc M B (u.hom.app (atStage B) z).unop

theorem column_foot (u : X ⟶ dualSheaf (rep M)) (B : Code) (z : X.obj.obj (atStage B)) :
    foot (column M u B z) =
      smoothMap ((u ≫ dualSheafZero _).hom.app (atStage B) z).unop :=
  Hom.ext fun _ => (dualZero_actual B _).symm

theorem column_natural (u : X ⟶ dualSheaf (rep M)) {B C : Code} (f : B ⟶ C)
    (z : X.obj.obj (atStage B)) :
    column M u C (X.obj.map (stageMap f) z) =
      (MixedTransport.dual (smoothMap f)).comp (column M u B z) := by
  unfold column
  rw [NatTrans.naturality_apply]
  exact Hom.ext fun _ => dualMap_actual f _

def columns (u : X ⟶ pairObject M) : Family (Carrier M) X :=
  ⟨fun B z => ⟨(column M (u ≫ pullback.fst _ _) B z,column M (u ≫ pullback.snd _ _) B z),by
    rw [column_foot,column_foot,Category.assoc,Category.assoc,pullback.condition]⟩,by
    intro B C f z
    exact Subtype.ext (Prod.ext (column_natural M _ f z) (column_natural M _ f z))⟩

theorem columns_injective : Function.Injective (columns M (X := X)) := by
  intro a b h
  apply pullback.hom_ext
  · ext U z
    apply Quiver.Hom.unop_inj
    apply (atArc M U.unop.unop).injective
    exact congrArg (fun q : Family (Carrier M) X => (q.val U.unop.unop z).val.1) h
  · ext U z
    apply Quiver.Hom.unop_inj
    apply (atArc M U.unop.unop).injective
    exact congrArg (fun q : Family (Carrier M) X => (q.val U.unop.unop z).val.2) h

def writeColumn (c : ∀ B : Code, X.obj.obj (atStage B) → Arc (Carrier M) (Carrier B))
    (e : ∀ {B C : Code} (f : B ⟶ C) z,
      c C (X.obj.map (stageMap f) z) = (MixedTransport.dual (smoothMap f)).comp (c B z)) :
    X ⟶ dualSheaf (rep M) := ⟨{
  app U := ↾fun z => Quiver.Hom.op (X := M) (Y := dual U.unop.unop)
    ((atArc M U.unop.unop).symm (c _ z))
  naturality U V f := by
    ext z
    apply Quiver.Hom.unop_inj
    apply (atArc M V.unop.unop).injective
    refine ((atArc M _).apply_symm_apply _).trans ((e f.unop.unop z).trans ?_)
    exact (congrArg (Hom.comp (MixedTransport.dual (smoothMap f.unop.unop)))
      ((atArc M _).apply_symm_apply (c _ z)).symm).trans
        (Hom.ext fun _ => (dualMap_actual f.unop.unop _).symm) }⟩


theorem columns_surjective : Function.Surjective (columns M (X := X)) := by
  intro p
  let a := writeColumn M (X := X) (fun B z => (p.val B z).val.1)
    (fun f z => congrArg (fun t => t.val.1) (p.property f z))
  let b := writeColumn M (X := X) (fun B z => (p.val B z).val.2)
    (fun f z => congrArg (fun t => t.val.2) (p.property f z))
  have ha (B z) : column M a B z = (p.val B z).val.1 := (atArc M B).apply_symm_apply _
  have hb (B z) : column M b B z = (p.val B z).val.2 := (atArc M B).apply_symm_apply _
  have e : a ≫ dualSheafZero _ = b ≫ dualSheafZero _ := by
    ext U z
    apply Quiver.Hom.unop_inj
    exact (column_foot M a U.unop.unop z).symm.trans
      ((congrArg foot (ha _ _)).trans ((p.val _ _).property.trans
        ((congrArg foot (hb _ _)).symm.trans (column_foot M b U.unop.unop z))))
  refine ⟨pullback.lift a b e,Subtype.ext (funext fun B => funext fun z => Subtype.ext ?_)⟩
  change (column M (pullback.lift a b e ≫ pullback.fst _ _) B z,
    column M (pullback.lift a b e ≫ pullback.snd _ _) B z) = _
  rw [pullback.lift_fst,pullback.lift_snd,ha,hb]

abbrev verticalRead (h : X ⟶ verticalObject (rep M)) :=
  represented M (h ≫ equalizer.ι _ _)

def assemblePair : pairObject M ⟶ verticalObject (rep M) :=
  let p := columns M (𝟙 _)
  (verticalMaps _ _).symm ⟨(represented M).symm (familyLift p),by
    rw [read_vertical,Equiv.apply_symm_apply]
    exact fun B z => (classify (p.val B z)).property⟩

theorem assemblePair_read (u : X ⟶ pairObject M) :
    verticalRead M (u ≫ assemblePair M) = familyLift (columns M u) := by
  have a : assemblePair M ≫ equalizer.ι _ _ =
      (represented M).symm (familyLift (columns M (𝟙 _))) := equalizer.lift_ι _ _
  unfold verticalRead
  rw [Category.assoc,a]
  apply Subtype.ext
  funext B z
  exact congrArg (fun q : Double (Carrier M) (pairObject M) =>
    q.val B (u.hom.app (atStage B) z)) ((represented M).apply_symm_apply _)

theorem assemblePair_bijective (X : Sh) :
    Function.Bijective (fun u : X ⟶ pairObject M => u ≫ assemblePair M) := by
  constructor
  · intro u v e
    have t := congrArg (verticalRead M) e
    dsimp only at t
    rw [assemblePair_read,assemblePair_read] at t
    apply columns_injective
    apply Subtype.ext
    funext B z
    apply classify.injective
    exact Subtype.ext (congrArg (fun q : Double (Carrier M) X => q.val B z) t)
  · intro h
    have v := ((verticalMaps X (rep M)) h).property
    obtain ⟨p,hp,_⟩ := unique_family _ ((read_vertical M _).mp v)
    obtain ⟨u,rfl⟩ := columns_surjective M p
    refine ⟨u,(cancel_mono (equalizer.ι _ _)).mp ((represented M).injective ?_)⟩
    exact (assemblePair_read M u).trans hp

def verticalIso : pairObject M ≅ verticalObject (rep M) where
  hom := assemblePair M
  inv := ((assemblePair_bijective M _).2 (𝟙 _)).choose
  inv_hom_id := ((assemblePair_bijective M _).2 (𝟙 _)).choose_spec
  hom_inv_id := by
    apply (assemblePair_bijective M _).1
    have h := ((assemblePair_bijective M _).2 (𝟙 _)).choose_spec
    dsimp only at h ⊢
    rw [Category.assoc,h,Category.comp_id,Category.id_comp]

/-- The base component in the vertical pullback is forced by projection. -/
theorem stationary_eq (F : Sh) :
    stationary F = prolongMap (dualSheafZero F) ≫ dualSheafZero F ≫ constant F := by
  ext U z
  refine (still_app (dualSheafZero (dualSheaf F) ≫ dualSheafZero F) U.unop.unop z).trans ?_
  have e := NatTrans.naturality_apply (dualSheafZero F).hom
    (stageMap (dualZero U.unop.unop)) z
  exact congrArg (F.obj.map (stageMap (inl U.unop.unop))) e

def verticalIn (F : Sh) : verticalObject F ⟶ dualSheaf (dualSheaf F) :=
  equalizer.ι _ _

def verticalBase (F : Sh) : verticalObject F ⟶ F :=
  verticalIn F ≫ prolongMap (dualSheafZero F) ≫ dualSheafZero F

theorem vertical_pullback (F : Sh) :
    IsPullback (verticalIn F) (verticalBase F) (prolongMap (dualSheafZero F)) (constant F) := by
  have comm : verticalIn F ≫ prolongMap (dualSheafZero F) = verticalBase F ≫ constant F := by
    rw [verticalBase,Category.assoc,Category.assoc,← stationary_eq]
    exact equalizer.condition _ _
  have fac (s : PullbackCone (prolongMap (dualSheafZero F)) (constant F)) :
      s.fst ≫ prolongMap (dualSheafZero F) = s.fst ≫ stationary F := by
    rw [stationary_eq,← Category.assoc,s.condition,Category.assoc,
      ← Category.assoc (constant F),constant_zero,Category.id_comp]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk comm
    (fun s => equalizer.lift s.fst (fac s)) ?_ ?_ ?_)
  · exact fun s => equalizer.lift_ι _ _
  · intro s
    change equalizer.lift _ _ ≫ verticalBase F = _
    rw [verticalBase,← Category.assoc,verticalIn,equalizer.lift_ι,
      ← Category.assoc,s.condition,Category.assoc,constant_zero,Category.comp_id]
  · intro s m h _
    exact (cancel_mono (equalizer.ι _ _)).mp (h.trans (equalizer.lift_ι _ _).symm)

end Orbifolds.ProbeLimits
