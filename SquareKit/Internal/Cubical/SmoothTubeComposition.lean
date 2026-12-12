import SquareKit.Internal.Cubical.SmoothTreeAlgebra
import SquareKit.Internal.Cubical.SmoothToNative
import SquareKit.Internal.Cubical.Representables

/-! Read a chosen composition on the box represented by a cap and its tube. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite IndexedTree Presheaf
universe u
variable {X Y Z : Siteᵒᵖ} {I J K : Cubeᵒᵖ} {M W : Ordinary.{u}}

section
variable {A P : Ordinary.{u}} {π : A ⟶ W} {φ : Extent P} {p : P ⟶ W}
structure HomogeneousOp (π : A ⟶ W) where
  run : ∀ {P : Ordinary.{u}} (p : P ⟶ W) (φ : Extent P), Box π (Line.const p) φ → (P ⟶ A)

namespace HomogeneousOp
variable (F : HomogeneousOp π)
structure Lawful (F : HomogeneousOp π) : Prop where
  over : ∀ {P : Ordinary.{u}} (p : P ⟶ W) (φ : Extent P) (b : Box π (Line.const p) φ),
    F.run p φ b ≫ π = p
  full : ∀ {P : Ordinary.{u}} (p : P ⟶ W) (φ : Extent P) (b : Box π (Line.const p) φ)
    {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (x : Value P X I) (h : Face.Full (φ.val x)),
    atLabel (F.run p φ b) x = b.tube x h (Cube.endpoint _ true)
  uniform : ∀ {P Q : Ordinary.{u}} (p : P ⟶ W) (φ : Extent P)
    (b : Box π (Line.const p) φ) (σ : Q ⟶ P),
    σ ≫ F.run p φ b = F.run (σ ≫ p) (φ.reindex σ) (b.reindex σ)

theorem run_congr {ψ : Extent P} {q : P ⟶ W} (b : Box π (Line.const p) φ)
    {c : Box π (Line.const q) ψ} (e : p = q) (d : φ = ψ) (cap : b.cap = c.cap)
    (tube : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (x : Value P X I) (hx hy r),
      b.tube x hx r = c.tube x hy r) : F.run p φ b = F.run q ψ c := by
  subst q ψ
  rw [Box.ext b cap (fun x h => tube x h h)]
end HomogeneousOp

def Composition.homogeneous (F : Composition π) : HomogeneousOp π where
  run p _ b := F.comp (.const p) _ b

theorem Composition.homogeneous_lawful {F : Composition π} (hF : F.Lawful) :
    F.homogeneous.Lawful where
  over _ _ _ := hF.over _ _ _
  full _ _ _ := hF.full _ _ _
  uniform _ _ _ _ := hF.uniform _ _ _ _

def treeOp (π : A ⟶ W) : HomogeneousOp (baseMap π) where
  run _ _ b := Homogeneous.top b

theorem treeOp_lawful (π : A ⟶ W) : (treeOp π).Lawful where
  over _ _ _ := Homogeneous.top_over _
  full {_} _ _ b {_ _} x h := Homogeneous.result_full b x h
  uniform _ _ _ σ := Homogeneous.uniform _ σ
end

namespace StageBox

abbrev probe (X : Siteᵒᵖ) (I : Cubeᵒᵖ) : Ordinary.{u} :=
  parameter X (representable I.unop)

def origin (X : Siteᵒᵖ) (I : Cubeᵒᵖ) : Value (probe.{u} X I) X I := (𝟙 X, ⟨𝟙 I.unop⟩)

theorem move_probe (x : Value (probe X I) Y J) (f : Y ⟶ Z) (k : J ⟶ K) :
    move x f k = (x.1 ≫ f, ⟨(x.2.down.op ≫ k).unop⟩) := move_pair x f k

theorem move_origin (f : X ⟶ Y) (k : I ⟶ J) :
    move (origin.{u} X I) f k = (f, ⟨k.unop⟩) :=
  (move_probe _ _ _).trans
    (Prod.ext (Category.id_comp f) (congrArg ULift.up (Category.comp_id k.unop)))

def observe (m : Value M X I) : probe X I ⟶ M :=
  transformation (P := probe X I) (W := M) (fun x => move m x.1 x.2.down.op)
    (fun x f k => by rw [move_move, move_probe]; rfl)

theorem observe_origin (m : Value M X I) : atLabel (observe m) (origin X I) = m := move_id m

theorem observe_move (m : Value M X I) (f : X ⟶ Y) (k : I ⟶ J) :
    observe (move m f k) = observe (M := probe X I) (X := Y) (I := J) (f, ⟨k.unop⟩) ≫ observe m := by
  apply NatTrans.ext
  funext Z
  apply NatTrans.ext
  funext K
  apply ConcreteCategory.hom_ext
  intro x
  change move (move m f k) x.1 x.2.down.op =
    atLabel (observe m) (move (W := probe X I) (f, ⟨k.unop⟩) x.1 x.2.down.op)
  rw [move_move]
  refine Eq.trans ?_ (congrArg (atLabel (observe m)) (move_probe (X := X) (I := I) (Y := Y) (J := J)
    (f, ⟨k.unop⟩) x.1 x.2.down.op)).symm
  rfl

def face (φ : Face.Carrier I.unop.dimension) : Extent (probe.{u} X I) where
  val x := Face.substitute x.2.down φ
  natural x f k := by rw [move_probe, Face.substitute_comp]; rfl

end StageBox

namespace IndexedTree
namespace TubeOver
open StageBox
variable {p : M ⟶ W} {φ : Face.Carrier I.unop.dimension} {m : Value M X I}
  {t : TubeBranches (Value M) X (I := I) φ} (ht : TubeOver (Projection.ofMap p) m t)

def box (ht : TubeOver (Projection.ofMap p) m t) :
    Box p (Line.const (observe (atLabel p m))) (face (X := X) (I := I) φ) where
  cap := observe m
  start := by
    apply NatTrans.ext
    funext Y
    apply NatTrans.ext
    funext J
    apply ConcreteCategory.hom_ext
    intro x
    exact label_move p m x.1 x.2.down.op
  tube x hx r := t x.2.down.op hx x.1 r
  over x hx r := ht.over x.2.down.op hx x.1 r
  natural x hx r f k hy := by
    revert hy
    rw [move_probe]
    intro hy
    exact ht.natural x.1 x.2.down.op hx r f k hy
  bottom x hx := ht.bottom x.2.down.op hx x.1

def finish (ht : TubeOver (Projection.ofMap p) m t) (F : HomogeneousOp p) : Value M X I :=
  atLabel (F.run _ _ ht.box) (origin X I)

theorem finish_over (ht : TubeOver (Projection.ofMap p) m t) {F : HomogeneousOp p} (hF : F.Lawful) :
    atLabel p (ht.finish F) = atLabel p m :=
  (congrArg (fun a => atLabel a (origin X I)) (hF.over _ _ ht.box)).trans (observe_origin _)

theorem finish_full (ht : TubeOver (Projection.ofMap p) m t) {F : HomogeneousOp p} (hF : F.Lawful)
    (f : X ⟶ Y) (k : I ⟶ J) (e : Face.Full (Face.substitute k.unop φ)) :
    move (ht.finish F) f k = t k e f (Cube.endpoint _ true) := by
  have eq : move (origin.{u} X I) f k = (f, ⟨k.unop⟩) :=
    move_origin f k
  unfold finish
  rw [← label_move, eq]
  exact hF.full _ _ ht.box (X := Y) (I := J) (f, ⟨k.unop⟩) e

theorem finish_move (ht : TubeOver (Projection.ofMap p) m t) {F : HomogeneousOp p} (hF : F.Lawful)
    (f : X ⟶ Y) (k : I ⟶ J) :
    move (ht.finish F) f k = (ht.restrict f k).finish F := by
  let s : Value (probe.{u} X I) Y J := (f, ⟨k.unop⟩)
  have eq : move (origin.{u} X I) f k = s :=
    move_origin f k
  unfold finish
  rw [← label_move, eq, ← observe_origin s]
  change atLabel (observe s ≫ _) (origin Y J) = _
  rw [hF.uniform]
  apply congrArg (fun a => atLabel a (origin Y J))
  apply HomogeneousOp.run_congr
  · rw [label_move, observe_move]
  · unfold Extent.reindex
    congr 1
    funext Z K x
    change Face.substitute (move s x.1 x.2.down.op).2.down φ =
      Face.substitute x.2.down (Face.substitute k.unop φ)
    rw [move_probe, Face.substitute_comp]
    rfl
  · exact (observe_move m f k).symm
  · intro Z K x hx hy r
    change t (move s x.1 x.2.down.op).2.down.op hx (move s x.1 x.2.down.op).1 r = _
    have he : ∀ (z : Value (probe.{u} X I) Z K) (hz : Face.Full (Face.substitute z.2.down φ)),
        z = (f ≫ x.1, ⟨(k ≫ x.2.down.op).unop⟩) →
        t z.2.down.op hz z.1 r = t (k ≫ x.2.down.op)
          (by unfold face at hy; dsimp only at hy; rw [Face.substitute_comp] at hy; exact hy) (f ≫ x.1) r := by
      rintro _ _ rfl
      rfl
    exact he _ hx (move_probe s x.1 x.2.down.op)

end TubeOver
end IndexedTree
end SquareKit.Cubical.SmoothModes
