import SquareKit.Internal.Cubical.SmoothTubeComposition

/-! Vary the starting point of a dependent path along a vertical
path, while keeping the ending point and the whole base line. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite IndexedTree Box
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} {P Q A W : Ordinary.{u}} {π : A ⟶ W}

namespace Line
def Above (K : Line P A) (π : A ⟶ W) (L : Line P W) : Prop :=
  ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (x : Value P X I) (r), atLabel π (K.val x r) = L.val x r

def traceMap (K : Line P A) : sides (Extent.top P) ⟶ A :=
  (K.reindex (parameter (Extent.top P))).eval (axis _)

end Line

namespace PathStart
abbrev cylinder (P : Ordinary.{u}) := sides (Extent.top P)

def edge (P : Ordinary.{u}) : Extent (cylinder P) :=
  ((axis (Extent.top P)).wall false).join ((axis (Extent.top P)).wall true)

theorem cases_edge (x : Value (cylinder P) X I) (h : Face.Full ((edge P).val x)) :
    x.r = Cube.endpoint _ false ∨ x.r = Cube.endpoint _ true :=
  Or.imp ((Face.full_endpoint_iff _ _).mp) ((Face.full_endpoint_iff _ _).mp)
    ((Face.full_join _ _).mp h)

variable (K H : Line P A)

open Classical in
def side (x : Value (cylinder P) X I) (s : Chain.Weight I) : Value A X I :=
  if x.r = Cube.endpoint _ false then H.val x.x s else K.val x.x (Cube.endpoint _ true)

theorem side_zero (x : Value (cylinder P) X I) (h : x.r = Cube.endpoint _ false) (s) :
    side K H x s = H.val x.x s := ite_eq_left h

theorem side_one (x : Value (cylinder P) X I) (h : x.r = Cube.endpoint _ true) (s) :
    side K H x s = K.val x.x (Cube.endpoint _ true) :=
  ite_eq_right (h ▸ Raw.endpoint_ne _)

variable {L : Line P W}
set_option backward.isDefEq.respectTransparency false in
def box (hK : K.Above π L) (hH : H.Above π (Line.const (L.atEnd false)))
    (start : H.atEnd false = K.atEnd false) :
    Box π (Line.const L.traceMap) (edge P) where
  cap := K.traceMap
  start := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    exact hK x.x x.r
  tube x _ := side K H x
  over x hx s := by
    change _ = L.val x.x x.r
    rcases cases_edge x hx with h | h
    · rw [side_zero _ _ x h, hH, h]; rfl
    · rw [side_one _ _ x h, hK, h]
  bottom x hx := by
    change _ = K.val x.x x.r
    rcases cases_edge x hx with h | h
    · rw [side_zero _ _ x h, h]
      exact congrArg (fun f => atLabel f x.x) start
    · rw [side_one _ _ x h, h]
  natural x hx s f k _ := by
    refine Eq.trans ?_ (congrArg (fun y => side K H y (Cube.comp k.unop s)) (Side.move_eq x f k)).symm
    rcases cases_edge x hx with h | h
    · rw [side_zero _ _ x h, side_zero K H (Side.restrict x f k) (by
        change Cube.comp k.unop x.r = _
        rw [h, Cube.comp_endpoint]), H.natural]
      rfl
    · rw [side_one _ _ x h, side_one K H (Side.restrict x f k) (by
        change Cube.comp k.unop x.r = _
        rw [h, Cube.comp_endpoint]), K.natural, Cube.comp_endpoint]
      rfl

variable {F : HomogeneousOp π} (hK : K.Above π L) (hH : H.Above π (Line.const (L.atEnd false)))
    (start : H.atEnd false = K.atEnd false)
include hK hH start

def changeStart (F : HomogeneousOp π) (hK : K.Above π L) (hH : H.Above π (Line.const (L.atEnd false)))
    (start : H.atEnd false = K.atEnd false) : Line P A where
  val {X I} x r := atLabel (F.run _ _ (box K H hK hH start)) (X := X) (I := I) ⟨x,rfl,r⟩
  natural x r f k := by
    let t : Side (Extent.top P) _ _ := ⟨x,rfl,r⟩
    let a := F.run _ _ (box K H hK hH start)
    exact (label_move a t f k).symm.trans (congrArg (atLabel a) (Side.move_eq t f k))

theorem above (hF : F.Lawful) : (changeStart K H F hK hH start).Above π L := by
  intro X I x r
  exact congrArg (fun a : cylinder P ⟶ W => atLabel a (X := X) (I := I) ⟨x,rfl,r⟩)
    (hF.over _ _ (box K H hK hH start))

theorem zero (hF : F.Lawful) : (changeStart K H F hK hH start).atEnd false = H.atEnd true := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  let y : Value (cylinder P) X I := ⟨x,rfl,Cube.endpoint _ false⟩
  have e : Face.Full ((edge P).val y) :=
    (Face.full_join _ _).mpr (Or.inl ((Face.full_endpoint_iff _ _).mpr rfl))
  exact (hF.full _ _ (box K H hK hH start) y e).trans (side_zero K H y rfl _)

theorem one (hF : F.Lawful) : (changeStart K H F hK hH start).atEnd true = K.atEnd true := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  let y : Value (cylinder P) X I := ⟨x,rfl,Cube.endpoint _ true⟩
  have e : Face.Full ((edge P).val y) :=
    (Face.full_join _ _).mpr (Or.inr ((Face.full_endpoint_iff _ _).mpr rfl))
  exact (hF.full _ _ (box K H hK hH start) y e).trans (side_one K H y rfl _)

theorem uniform (hF : F.Lawful) (σ : Q ⟶ P) :
    (changeStart K H F hK hH start).reindex σ =
      changeStart (K.reindex σ) (H.reindex σ) F (L := L.reindex σ)
        (fun x => hK (atLabel σ x)) (fun x => hH (atLabel σ x))
        (congrArg (σ ≫ ·) start) := by
  have e := hF.uniform _ _ (box K H hK hH start) (sideChange (Extent.top P) σ)
  unfold changeStart Line.reindex
  congr 1
  funext X I x r
  exact congrArg (fun a : cylinder Q ⟶ A => atLabel a (X := X) (I := I) ⟨x,rfl,r⟩) e

end PathStart
end SquareKit.Cubical.SmoothModes
