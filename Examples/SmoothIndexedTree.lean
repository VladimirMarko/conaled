import SquareKit.Internal.Cubical.SmoothIndexedTree
import Examples.SmoothGeometricSite

/-! Boundary and separation tests for indexed trees. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace Examples.SmoothIndexedTree
open CategoryTheory Opposite SquareKit SquareKit.Cubical SquareKit.Cubical.SmoothModes
open SmoothPresentationSite SmoothGeometricSite IndexedTree
universe u

abbrev zero := op (op zeroStage)
abbrev one := op (⟨1⟩ : Cube)
abbrev vertex := op (⟨0⟩ : Cube)
abbrev flags : Ordinary.{0} := (Functor.const Siteᵒᵖ).obj ((Functor.const Cubeᵒᵖ).obj Bool)

def emptyDatum : Descent (trees (𝟙 flags)) (X := zero) ⊥ one where
  get {_} _ {_ _} _ h := False.elim h
  natural {_ _} _ _ {_ _} _ h := False.elim h
  omit_zero {_} _ {_ _ _ _} _ h := False.elim h

def emptyPatch (b : Bool) : Total (𝟙 flags) zero one :=
  patch (SmoothOpenSite.finite_topology_le _ empty_cover) b emptyDatum (by
    apply Descent.ext
    funext J k Y Z f hf
    exact False.elim hf)

/-- The same empty patch lies over two different parameters. -/
theorem parameter_matters :
    (emptyPatch false).tree = (emptyPatch true).tree ∧ emptyPatch false ≠ emptyPatch true :=
  ⟨rfl, fun e => Bool.false_ne_true (congrArg Total.base e)⟩

abbrev toZero : one ⟶ vertex := Quiver.Hom.op (Cube.endpoint ⟨0⟩ false)

/-- Collapse the generic weight on the proper joint cover. -/
theorem joint_zero {A W : Ordinary.{u}} {π : A ⟶ W} (t : Total π (op (op line)) one) :
    let S := principalSieve line lineOpens
    let hs := SmoothOpenSite.finite_topology_le _ line_cover
    let f := 𝟙 (op (op line))
    (IndexedTree.inverse S hs t (𝟙 one.unop)).restrict f toZero =
      reassemble _ (SmoothOpenSite.topology.pullback_stable f.unop hs) (t.restrict f toZero) := by
  intro S hs f
  rw [inverse_restrict]
  have e : Cube.comp toZero.unop (𝟙 one.unop) = Cube.endpoint vertex.unop false :=
    Category.comp_id toZero.unop
  rw [e, inverse_zero]

def badTube : TubeBranches (Raw flags) zero (I := one) (Face.atom 0 false) :=
  fun {J} _ _ {_} _ _ => .leaf (decide (J.unop.dimension = 1))

def bad : Raw flags zero one :=
  .hcomp (Face.atom 0 false) Bool.false_ne_true (.leaf false) badTube

/-- A raw tube can change its answer when a total face is restricted again. -/
theorem raw_composition_fails : ¬ bad.Composes := by
  intro h
  let k : one ⟶ one := Quiver.Hom.op (Cube.endpoint ⟨1⟩ false)
  have e := h (𝟙 zero) k (𝟙 zero) toZero
  have left : bad.act (𝟙 zero) k = Raw.leaf true :=
    Raw.comp_full (A := flags) (X := zero) (h := Bool.false_ne_true) (I := one) (φ := Face.atom 0 false)
      (.leaf false) badTube (𝟙 zero) k rfl
  have right : bad.act (𝟙 zero ≫ 𝟙 zero) (k ≫ toZero) = Raw.leaf false :=
    Raw.comp_full (A := flags) (X := zero) (h := Bool.false_ne_true) (I := one) (φ := Face.atom 0 false)
      (.leaf false) badTube (𝟙 zero ≫ 𝟙 zero) (k ≫ toZero) rfl
  rw [left, right] at e
  change Raw.leaf (A := flags) (X := zero) (I := vertex) true = .leaf false at e
  cases e

end Examples.SmoothIndexedTree
