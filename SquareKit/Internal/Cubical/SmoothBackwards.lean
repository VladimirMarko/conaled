import SquareKit.Internal.Cubical.SmoothFilling
import SquareKit.Internal.Cubical.IntervalReversal

/-! Fill from one back to zero. Inputs and outputs use the original
coordinate, including the prescribed tube. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite IndexedTree
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} {A W P Q : Ordinary.{u}}

def Chain.reverse (r : Chain.Weight I) : Chain.Weight I := Cube.comp r Cube.reversal

theorem Chain.reverse_reverse (r : Chain.Weight I) : reverse (reverse r) = r :=
  (@Category.assoc Cube _ I.unop ⟨1⟩ ⟨1⟩ ⟨1⟩ r Cube.reversal Cube.reversal).trans
    ((congrArg (Cube.comp r) Cube.reversal_twice).trans (@Category.comp_id Cube _ I.unop ⟨1⟩ r))

def Line.reverse (L : Line P W) : Line P W where
  val x r := L.val x (Chain.reverse r)
  natural x r f k := by
    rw [L.natural]
    exact congrArg (L.val _) (Category.assoc k.unop r Cube.reversal).symm

theorem Line.reverse_atEnd (L : Line P W) (b : Bool) :
    L.reverse.atEnd b = L.atEnd (!b) := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  exact congrArg (L.val x) (Cube.endpoint_reversal _ b)

structure EndBox (π : A ⟶ W) (L : Line P W) (φ : Extent P) where
  cap : P ⟶ A
  start : cap ≫ π = L.atEnd true
  tube : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (x : Value P X I), Face.Full (φ.val x) →
    Chain.Weight I → Value A X I
  over : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (x : Value P X I) (h r), atLabel π (tube x h r) = L.val x r
  natural : ∀ {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} (x : Value P X I) (h r) (f : X ⟶ Y) (k : I ⟶ J) (h'),
    move (tube x h r) f k = tube (move x f k) h' (Cube.comp k.unop r)
  top : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (x : Value P X I) (h),
    tube x h (Cube.endpoint _ true) = atLabel cap x

variable {π : A ⟶ W} {φ : Extent P} {L : Line P W}
namespace EndBox
variable (b : EndBox π L φ)

def reverse : Box π L.reverse φ where
  cap := b.cap
  start := b.start.trans (L.reverse_atEnd false).symm
  tube x h r := b.tube x h (Chain.reverse r)
  over x h r := b.over x h _
  natural x h r f k h' := by
    rw [b.natural _ _ _ _ _ h']
    exact congrArg (b.tube _ h') (Category.assoc k.unop r Cube.reversal).symm
  bottom x h := (congrArg (b.tube x h) (Cube.endpoint_reversal _ false)).trans (b.top _ _)

def reindex (σ : Q ⟶ P) : EndBox π (L.reindex σ) (φ.reindex σ) where
  cap := σ ≫ b.cap
  start := by rw [Category.assoc, b.start]; rfl
  tube x := b.tube (atLabel σ x)
  over x := b.over (atLabel σ x)
  natural x h r f k h' := by
    change Face.Full (φ.val (atLabel σ (move x f k))) at h'
    revert h'
    rw [label_move]
    intro h'
    exact b.natural _ _ _ _ _ _
  top x := b.top (atLabel σ x)
end EndBox

namespace Composition
variable (F : Composition π) (b : EndBox π L φ)

def backwards : Line P A := (F.fill b.reverse).reverse

theorem backwards_over (hF : F.Lawful) (x : Value P X I) (r : Chain.Weight I) :
    atLabel π ((F.backwards b).val x r) = L.val x r :=
  (F.fill_over b.reverse hF x (Chain.reverse r)).trans (congrArg (L.val x) (Chain.reverse_reverse r))

theorem backwards_tube (hF : F.Lawful) (x : Value P X I) (h : Face.Full (φ.val x)) (r) :
    (F.backwards b).val x r = b.tube x h r :=
  (F.fill_tube b.reverse hF x h (Chain.reverse r)).trans
    (congrArg (b.tube x h) (Chain.reverse_reverse r))

theorem backwards_start (hF : F.Lawful) : (F.backwards b).atEnd true = b.cap :=
  ((F.fill b.reverse).reverse_atEnd true).trans (F.fill_start b.reverse hF)

theorem backwards_finish (hF : F.Lawful) :
    (F.backwards b).atEnd false = F.comp L.reverse φ b.reverse :=
  ((F.fill b.reverse).reverse_atEnd false).trans (F.fill_finish b.reverse hF)

theorem backwards_uniform (hF : F.Lawful) (σ : Q ⟶ P) :
    (F.backwards b).reindex σ = F.backwards (b.reindex σ) :=
  congrArg Line.reverse (F.fill_uniform b.reverse hF σ)

end Composition
end SquareKit.Cubical.SmoothModes
