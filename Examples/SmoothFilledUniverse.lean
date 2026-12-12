import Examples.SmoothIndexedTree
import SquareKit.Internal.Cubical.SmoothFilledUniverse

/-! The throughout face is stricter than both endpoints. A proper
external face still computes exactly after mixed restriction. -/

set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothFilledUniverse
open CategoryTheory Limits Opposite SquareKit SquareKit.Cubical SquareKit.Cubical.SmoothModes
open SmoothPresentationSite IndexedTree SmoothIndexedTree Mixed Decoding

abbrev ends := (dimension.wall false).join (dimension.wall true)

theorem endpoints_insufficient :
    let x : Value SmoothIndexedTree.segment zero vertex := ⟨Cube.endpoint _ false⟩
    (∀ i, Face.Full (ends.val (moving.val x (Cube.endpoint _ i)))) ∧
    ¬ Face.Full ((moving.throughout ends).val x) := by
  intro x
  constructor
  · intro i
    cases i <;> rfl
  · change ¬ Face.Full (Face.allFresh (Face.join (Face.atom (0 : Fin 1) false) (Face.atom 0 true)))
    rw [Face.allFresh_boundary]
    exact Bool.false_ne_true

theorem newly_total {P : Ordinary.{1}} {L : Line P unitContext}
    {φ : Extent P} (b : Box (toUnit baseCodes.{0}) L φ) {X Y : Siteᵒᵖ}
    (f : X ⟶ Y) (x : Value P X one) (h : φ.val x = Face.atom 0 false) :
    let y := move x f toZero
    ¬ Face.Full (φ.val x) ∧ ∃ hy : Face.Full (φ.val y),
      move (W := baseCodes.{0}) (atLabel (universeComposition.comp L φ b) x) f toZero =
        b.tube y hy (Cube.endpoint _ true) := by
  intro y
  have hy : Face.Full (φ.val y) := by
    unfold y
    rw [← φ.natural, h]
    rfl
  refine ⟨by rw [h]; exact Bool.false_ne_true, hy, ?_⟩
  exact (label_move _ x _ _).symm.trans (universeComposition_lawful.full L φ b y hy)

theorem boundary_operation {P : Ordinary.{1}} (φ : Extent P) (c : P ⟶ baseCodes.{0})
    (L : Line φ.part baseCodes) (h : L.atEnd false = φ.incl ≫ c) :
    let D := endpoints φ c L h
    let g := D.glue composition_lawful
    let G := Composition.pull_lawful composition_lawful D.far
    let F := Composition.pull_lawful composition_lawful D.near
    Composition.pull (g.compose_lawful (D.lawful composition_lawful) F G) g.square =
      Composition.pull composition_lawful D.far := by
  intro D g G F
  exact g.recover (D.lawful composition_lawful) F G

end Examples.SmoothFilledUniverse
