import SquareKit.Internal.Cubical.SmoothCodePath
import Examples.SmoothTransportFiberExample

/-! Keep a nonconstant witness on a newly full wall, and compare
codes with independently supplied compositions. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothCodePath
open CategoryTheory Opposite SquareKit SquareKit.Cubical SquareKit.Cubical.SmoothModes
open IndexedTree SmoothIndexedTree SmoothTransportFiber Mixed Decoding

abbrev projection := baseMap (𝟙 base)

def datum : PartialFiber projection (𝟙 _) face where
  b := leaf
  y := problem.p.atEnd false
  path := problem.p
  above := problem.above
  start := rfl
  finish := problem.finish

abbrev result := (VerticalInverse.refl projection).path datum lawful lawful

theorem preserve : result.reindex face.incl = problem.p ∧ result.atEnd false ≠ result.atEnd true := by
  have e : result.reindex face.incl = problem.p :=
    (VerticalInverse.refl projection).path_face datum lawful lawful
  refine ⟨e, fun h => nonconstant ?_⟩
  rw [← e]
  exact congrArg (face.incl ≫ ·) h

theorem specialize :
    let x : Value base zero one := ⟨𝟙 _⟩
    let y := move x (𝟙 zero) toZero
    ¬ Face.Full (face.val x) ∧ ∃ h : Face.Full (face.val y), ∀ j,
      result.val y j = problem.p.val (X := zero) (I := vertex) ⟨y, h⟩ j := by
  intro x y
  refine ⟨becomes_full.1, rfl, fun j => ?_⟩
  exact congrArg (fun K : Line face.part (trees (𝟙 base)) =>
    K.val (X := zero) (I := vertex) ⟨y, rfl⟩ j) preserve.1

universe u
theorem compare {T W : Ordinary.{u}} (p : T ⟶ W) {G H : Composition p} (g : G.Lawful) (h : H.Lawful) :
    let code (D : Filled _) := raise.{u, u+1}.map (presentation.counitIso.app W).inv ≫
      presentation.functor.map (filledSystem.code D)
    ∃ L : Line (raise.{u, u+1}.obj W) baseCodes,
      L.atEnd false = code (ofComposition p g) ∧ L.atEnd true = code (ofComposition p h) :=
  code_path (filled_pullback p g) (filled_pullback p h) (VerticalInverse.refl _)

end Examples.SmoothCodePath
