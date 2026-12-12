import SquareKit.Internal.Cubical.SmoothExtentPart
import SquareKit.Internal.Cubical.SmoothSectionComposition

/-! Adjust backward transport along a prescribed partial path and then fill
forward to obtain a total lift of its endpoint. -/

set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Transport
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree Box PathStart
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ}
variable {P Q W A : Ordinary.{u}} {π : A ⟶ W} {F : Composition π}
  {L : Line P W} {φ : Extent P}

/-- A partial element in the homotopy fiber of backward transport at a. -/
structure Problem (F : Composition π) (L : Line P W) (φ : Extent P) where
  a : P ⟶ A
  ha : a ≫ π = L.atEnd false
  t : φ.part ⟶ A
  ht : t ≫ π = φ.incl ≫ L.atEnd true
  p : Line φ.part A
  above : p.Above π (Line.const (φ.incl ≫ L.atEnd false))
  start : p.atEnd false = (F.returnLine (L.reindex φ.incl) t ht).atEnd false
  finish : p.atEnd true = φ.incl ≫ a

namespace Problem
variable (d : Problem F L φ) (hF : F.Lawful)

def reindex (hF : F.Lawful) (σ : Q ⟶ P) : Problem F (L.reindex σ) (φ.reindex σ) where
  a := σ ≫ d.a
  ha := (Category.assoc _ _ _).trans (congrArg (σ ≫ ·) d.ha)
  t := φ.along σ ≫ d.t
  ht := (Category.assoc _ _ _).trans (congrArg (φ.along σ ≫ ·) d.ht)
  p := d.p.reindex (φ.along σ)
  above x := d.above (atLabel (φ.along σ) x)
  start := (congrArg (φ.along σ ≫ ·) d.start).trans
    (congrArg (fun M => Line.atEnd M false)
      (F.backwards_uniform (Composition.emptyEndBox (L := L.reindex φ.incl) d.ht) hF (φ.along σ)))
  finish := congrArg (φ.along σ ≫ ·) d.finish

abbrev back := F.returnLine (L.reindex φ.incl) d.t d.ht

def correction (hF : F.Lawful) : Line (cylinder φ.part) A :=
  F.fill (box d.back d.p (F.returnLine_over hF d.ht) d.above d.start)

include hF
theorem left (x : Value φ.part X I) (j) :
    (d.correction hF).val (X := X) (I := I) ⟨x, rfl, Cube.endpoint _ false⟩ j = d.p.val x j := by
  let y : Value (cylinder φ.part) X I := ⟨x, rfl, Cube.endpoint _ false⟩
  have hy : Face.Full ((edge φ.part).val y) :=
    (Face.full_join _ _).mpr (.inl ((Face.full_endpoint_iff _ _).mpr rfl))
  exact (F.fill_tube _ hF y hy j).trans (side_zero d.back d.p y rfl j)

theorem right (x : Value φ.part X I) (j) :
    (d.correction hF).val (X := X) (I := I) ⟨x, rfl, Cube.endpoint _ true⟩ j = atLabel d.t x := by
  let y : Value (cylinder φ.part) X I := ⟨x, rfl, Cube.endpoint _ true⟩
  have hy : Face.Full ((edge φ.part).val y) :=
    (Face.full_join _ _).mpr (.inr ((Face.full_endpoint_iff _ _).mpr rfl))
  exact (F.fill_tube _ hF y hy j).trans ((side_one d.back d.p y rfl j).trans
    (congrArg (fun a => atLabel a x) (F.returnLine_start hF (L := L.reindex φ.incl) d.ht)))

def forwardBox (hF : F.Lawful) : Box π L φ where
  cap := d.a
  start := d.ha
  tube {X I} x h i := (d.correction hF).val (X := X) (I := I) ⟨⟨x, h⟩, rfl, i⟩ (Cube.endpoint _ true)
  over {X I} x h i := F.fill_over (box d.back d.p (F.returnLine_over hF d.ht) d.above d.start) hF (X := X) (I := I) ⟨⟨x, h⟩, rfl, i⟩ _
  bottom {X I} x h := (d.left hF (X := X) (I := I) ⟨x, h⟩ _).trans
    (congrArg (fun a : φ.part ⟶ A => atLabel a (X := X) (I := I) ⟨x, h⟩) d.finish)
  natural {X Y I J} x h i f k _ := by
    have l := (d.correction hF).natural (X := X) (I := I) ⟨⟨x, h⟩, rfl, i⟩ (Cube.endpoint _ true) f k
    rw [Cube.comp_endpoint, Side.move_eq, Side.restrict, φ.part_move] at l
    exact l

abbrev forward (hF : F.Lawful) := F.fill (d.forwardBox hF)
abbrev lift (hF : F.Lawful) := (d.forward hF).atEnd true

theorem lift_over : d.lift hF ≫ π = L.atEnd true :=
  Line.Above.atEnd (K := d.forward hF) (fun x i => F.fill_over _ hF x i) true

theorem lift_face : φ.incl ≫ d.lift hF = d.t := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  exact (F.fill_tube (d.forwardBox hF) hF x.val x.property _).trans (d.right hF x _)

abbrev down (hF : F.Lawful) := F.returnLine L (d.lift hF) (d.lift_over hF)

theorem down_face : (d.down hF).reindex φ.incl = d.back := by
  refine (F.backwards_uniform (Composition.emptyEndBox (d.lift_over hF)) hF φ.incl).trans ?_
  exact SectionSpace.returnLine_congr F
    (u := ((Composition.emptyEndBox (d.lift_over hF)).reindex φ.incl).start)
    (v := d.ht) rfl (d.lift_face hF)

end Problem
end SquareKit.Cubical.SmoothModes.Transport
