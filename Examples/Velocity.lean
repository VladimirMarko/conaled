import SquareKit.SmoothRealPointCovers
import Examples.VerticalFamilies
import Applications.Orbifolds.VelocityRestriction
import Examples.VerticalStack

/-! Double velocities of the additive stabilizer. -/
noncomputable section
namespace Examples.Velocity
open CategoryTheory Limits SquareKit SmoothOpenSite SmoothPresentationSite SheafRelation
open Examples.ProlongGroupoid
local notation "Sh" => Sheaf SmoothOpenSite.topology Type
local notation "D" => SmoothOpenSite.infinitesimal
local notation "L" => SmoothOpenSite.scalar
variable {X Y : Sh}

abbrev path (a b : X ⟶ L) := (affinePair X).symm (a,b)
abbrev surface (a b c d : X ⟶ L) := path (path a b) (path c d)

theorem path_apply (a b : X ⟶ L) (U : Siteᵒᵖ) (t : (D).obj.obj U) (x : X.obj.obj U) :
    (path a b).hom.app U (t,x) =
      (a.hom.app U x : Carrier U.unop.unop) + b.hom.app U x * t.val := by
  change (SheafFunction.uncurry (SheafRelation.lift a b ≫ SmoothOpenSite.kl.hom)).hom.app U (t,x) = _
  rw [SheafFunction.uncurry_evaluation]
  exact
    SheafFunction.evaluation_curry_apply
      (PresentationGeometry.affineBody (J := SmoothOpenSite.topology)) U t (a.hom.app U x,b.hom.app U x)

theorem path_zero (a b : X ⟶ L) : parameterZero X ≫ path a b = a := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  ext x
  change (path a b).hom.app U (⟨0,by simp⟩,x) = _
  rw [path_apply]
  rw [mul_zero,add_zero]
  rfl

theorem path_const (a : X ⟶ L) : path a (zero X) = snd D X ≫ a := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  ext x
  change (path a (zero X)).hom.app U (x.1,x.2) = _
  rw [path_apply]
  change _ + (0 : Carrier U.unop.unop) * _ = _
  rw [zero_mul,add_zero]
  rfl


theorem parameter {Z : Sh} (r : Z ⟶ X) (a b : X ⟶ L) :
    SheafFunction.parameterMap D r ≫ path a b = path (r ≫ a) (r ≫ b) := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  ext x
  change (path a b).hom.app U (x.1,r.hom.app U x.2) =
    (path _ _).hom.app U (x.1,x.2)
  rw [path_apply,path_apply]
  rfl

abbrev Plane (X : Sh) := product D (product D X)
def vertical (h : Plane X ⟶ L) : Prop :=
  SheafFunction.parameterMap D (parameterZero X) ≫ h =
    snd D X ≫ parameterZero X ≫ parameterZero (product D X) ≫ h

theorem criterion (a b c d : X ⟶ L) : vertical (surface a b c d) ↔ c = zero X := by
  unfold vertical surface
  rw [parameter,path_zero,path_zero,path_zero,path_zero,← path_const]
  exact ⟨fun h => congrArg Prod.snd ((affinePair X).symm.injective h),fun h => by rw [h]⟩

abbrev Pair (X : Sh) := {p : (product D X ⟶ L) × (product D X ⟶ L) //
    parameterZero X ≫ p.1 = parameterZero X ≫ p.2}

def bind (a b d : X ⟶ L) : Pair X :=
  ⟨(path a b,path a d), (path_zero a b).trans (path_zero a d).symm⟩

def glue (p : Pair X) : {h : Plane X ⟶ L // vertical h} :=
  let c := affinePair X p.val.1
  let d := affinePair X p.val.2
  ⟨surface c.1 c.2 (zero X) d.2,(criterion _ _ _ _).mpr rfl⟩

theorem glue_bind (a b d : X ⟶ L) :
    (glue (bind a b d)).val = surface a b (zero X) d := by
  simp only [glue,bind,path,Equiv.apply_symm_apply]


theorem pair_cases (p : Pair X) : ∃ a b d, p = bind a b d := by
  obtain ⟨⟨u,v⟩,h⟩ := p
  obtain ⟨⟨a,b⟩,rfl⟩ := (affinePair X).symm.surjective u
  obtain ⟨⟨c,d⟩,rfl⟩ := (affinePair X).symm.surjective v
  change parameterZero X ≫ path a b = parameterZero X ≫ path c d at h
  rw [path_zero,path_zero] at h
  subst c
  exact ⟨a,b,d,rfl⟩

def unglue (h : {h : Plane X ⟶ L // vertical h}) : Pair X :=
  let p := affinePair (product D X) h.val
  let c := affinePair X p.1
  bind c.1 c.2 (affinePair X p.2).2

theorem unglue_surface (a b d : X ⟶ L) (e : vertical (surface a b (zero X) d)) :
    unglue ⟨surface a b (zero X) d,e⟩ = bind a b d := by
  simp only [unglue,surface,path,Equiv.apply_symm_apply]

def additiveLift (X : Sh) : Pair X ≃ {h : Plane X ⟶ L // vertical h} where
  toFun := glue
  invFun := unglue
  left_inv p := by
    obtain ⟨a,b,d,rfl⟩ := pair_cases p
    have e := (criterion a b (zero X) d).mpr rfl
    rw [show glue (bind a b d) = ⟨surface a b (zero X) d,e⟩ from
      Subtype.ext (glue_bind _ _ _),unglue_surface]
  right_inv h := by
    obtain ⟨h,e⟩ := h
    obtain ⟨⟨u,v⟩,rfl⟩ := (affinePair (product D X)).symm.surjective h
    obtain ⟨⟨a,b⟩,rfl⟩ := (affinePair X).symm.surjective u
    obtain ⟨⟨c,d⟩,rfl⟩ := (affinePair X).symm.surjective v
    have eq := (criterion a b c d).mp e
    subst c
    apply Subtype.ext
    rw [unglue_surface]
    exact glue_bind _ _ _


theorem path_add (a b c d : X ⟶ L) :
    add (path a b) (path c d) = path (add a c) (add b d) := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  ext x
  change ((path a b).hom.app U (x.1,x.2) : Carrier U.unop.unop) +
    (path c d).hom.app U (x.1,x.2) = (path _ _).hom.app U (x.1,x.2)
  rw [path_apply,path_apply,path_apply]
  change _ = (a.hom.app U x.2 + c.hom.app U x.2 : Carrier U.unop.unop) +
    (b.hom.app U x.2 + d.hom.app U x.2) * x.1.val
  ring

def arrow (a b d : X ⟶ L) : origin X ⟶ origin X :=
  (translations X).symm ((additiveLift X (bind a b d)).val)

theorem read_arrow (a b d : X ⟶ L) :
    translations X (arrow a b d) = surface a b (zero X) d :=
  ((translations X).apply_symm_apply _).trans (glue_bind _ _ _)

theorem arrow_comp (a b d a' b' d' : X ⟶ L) :
    arrow a b d ≫ arrow a' b' d' = arrow (add a a') (add b b') (add d d') := by
  apply (translations X).injective
  rw [compose,read_arrow,read_arrow,read_arrow]
  unfold surface
  rw [path_add,path_add,path_add]
  have h : add (zero X) (zero X) = zero X := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext U
    ext x
    exact zero_add (0 : Carrier U.unop.unop)
  rw [h]

theorem change (r : Y ⟶ X) (a b d : X ⟶ L) :
    SheafFunction.parameterMap D (SheafFunction.parameterMap D r) ≫
      translations X (arrow a b d) =
    translations Y (arrow (r ≫ a) (r ≫ b) (r ≫ d)) := by
  rw [read_arrow,read_arrow]
  unfold surface
  rw [parameter,parameter,parameter]
  rfl


open Orbifolds.Velocity Orbifolds.QuarterTurn Examples.SmoothTorsors

def fromBase (H : Type) [Group H] (X : Sh) :
    SheafTorsor.Torsor (locallyConstantGroup H) X ≌ Pairs H X := by
  let _ : (base H X).IsEquivalence :=
    inferInstanceAs (parameterTorsorEquivalence (H := H) X).inverse.IsEquivalence
  let _ := second (base H X) (base H X)
  exact (readBase H X).asEquivalence.symm

def atFixedPoint := (fromBase C4 point).trans (classify C4 point)

theorem retains_turn :
    atFixedPoint.functor.map (loop quarterTurn) ≠ atFixedPoint.functor.map (loop 1) :=
  fun e => nonidentity_loop (atFixedPoint.functor.map_injective e)

def restrictionSquare (f : Y ⟶ X) := natural C4 f
def successive {Z : Sh} (f : Y ⟶ X) (g : Z ⟶ Y) := composite C4 f g
theorem successive_agree {Z : Sh} (f : Y ⟶ X) (g : Z ⟶ Y) (x : Pairs C4 X) :
    (natural C4 g).hom.app ((pull C4 f).obj x) ≫
      (pullRaw C4 g).map ((natural C4 f).hom.app x) ≫
      (rawComp C4 f g).hom.app ((rawLift C4 X).obj x) = (composite C4 f g).hom.app x := paste C4 f g x
def normalizedSquare (f : Y ⟶ X) := normalized C4 f

end Examples.Velocity

namespace Examples.Velocity
open CategoryTheory SquareKit SmoothOpenSite SmoothPresentationSite Examples.ProlongGroupoid
open Orbifolds.MixedProbe SquareKit.SmoothGeometricKL
local notation "L" => SmoothOpenSite.scalar
local notation "Sh" => Sheaf SmoothOpenSite.topology Type
variable {X : Sh}

def constant (X : Sh) (r : ℝ) : X ⟶ L := ⟨{
  app U := ↾fun _ => algebraMap ℝ (Carrier U.unop.unop) r
  naturality U V f := by
    ext x
    exact ((smoothMap f.unop.unop).toAlgHom.commutes r).symm }⟩

def read (x : X.obj.obj (atStage (free 0))) (a : X ⟶ L) : ℝ :=
  realEvaluation (a.hom.app _ x)

theorem read_constant (x : X.obj.obj (atStage (free 0))) (r : ℝ) :
    read x (constant X r) = r := realEvaluation.toAlgHom.commutes r

def scalarJet (x : X.obj.obj (atStage (free 0))) (f : origin X ⟶ origin X) : W :=
  let p := coefficients X f
  ⟨⟨read x p.1.1,read x p.1.2⟩,⟨read x p.2.1,read x p.2.2⟩⟩

theorem jet (x : X.obj.obj (atStage (free 0))) (a b d : X ⟶ L) :
    scalarJet x (arrow a b d) = ⟨⟨read x a,read x b⟩,⟨0,read x d⟩⟩ := by
  have h : coefficients X (arrow a b d) = ((a,b),(zero X,d)) := by
    change Equiv.prodCongr (affinePair X) (affinePair X)
      (affinePair _ (translations X (arrow a b d))) = _
    rw [read_arrow]
    simp [surface,path]
  unfold scalarJet
  rw [h]
  have hz : read x (zero X) = 0 := map_zero realEvaluation.toAlgHom
  simp only [hz]
  rfl

theorem ordinary (x : X.obj.obj (atStage (free 0))) (u w : ℝ) :
    scalarJet x (arrow (constant X 1) (constant X u) (constant X w)) =
      Orbifolds.VerticalFamilies.assemble (Examples.VerticalFamilies.pairAt u w)
        (SmoothAlgebra.generator 0) := by
  rw [jet,read_constant,read_constant,read_constant,Examples.VerticalFamilies.coefficient]

theorem varies : arrow (zero L) (zero L) (𝟙 L) ≠ arrow (zero L) (zero L) (zero L) := by
  intro h
  let x : (L).obj.obj (atStage (free 0)) := 1
  have e := congrArg (fun f => (scalarJet (X := L) x f).snd.snd) h
  simp only [jet] at e
  have a : read (X := L) x (𝟙 L) = 1 := map_one realEvaluation.toAlgHom
  have b : read (X := L) x (zero L) = 0 := map_zero realEvaluation.toAlgHom
  exact one_ne_zero (a.symm.trans (e.trans b))
end Examples.Velocity
