import SquareKit.Internal.Cubical.SmoothFromNative
import Examples.SmoothPointPatch
import SquareKit.Internal.Cubical.Representables
import SquareKit.Internal.Cubical.SmoothTreeCompose
import SquareKit.Internal.Cubical.SmoothTreeSize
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

theorem small_over_large_identity (W : Ordinary.{u}) : SmallFibers.{u,0} (baseMap (𝟙 W)) := by
  apply SmallFibers.trees
  intro X I w
  change Small.{0} {a : Value W X I // a = w}
  apply small_of_injective (f := fun _ => ())
  exact fun a b _ => Subtype.ext (a.property.trans b.property.symm)

def collapse : flags ⟶ flags :=
  (Functor.const Siteᵒᵖ).map ((Functor.const Cubeᵒᵖ).map (↾fun _ : Bool => false))

theorem collapse_square : IsPullback collapse (𝟙 flags) (𝟙 flags) collapse :=
  IsPullback.of_vert_isIso ⟨by simp⟩

/-- The projected empty patches coincide. Their unique lifts are
distinguished by the base component of the pullback. -/
theorem collapse_empty :
    let m := mapTrees collapse_square.w
    IsPullback m (baseMap (𝟙 flags)) (baseMap (𝟙 flags)) collapse ∧
      atLabel m (emptyPatch true) = atLabel m (emptyPatch false) ∧
      emptyPatch true ≠ emptyPatch false := by
  intro m
  refine ⟨mapTrees_pullback collapse_square, ?_, Ne.symm parameter_matters.2⟩
  refine Total.ext rfl ?_
  exact congrArg (Raw.map collapse) parameter_matters.1.symm

/-- Relabeling on the joint cover commutes with the inverse path
at its generic coordinate, retaining every zero-weight equation. -/
theorem collapse_joint (t : Total (𝟙 flags) (op (op line)) one) :
    let m := mapTrees collapse_square.w
    let S := principalSieve line lineOpens
    let hs := SmoothOpenSite.finite_topology_le _ line_cover
    atLabel m (IndexedTree.inverse S hs t (𝟙 one.unop)) =
      IndexedTree.inverse S hs (atLabel m t) (𝟙 one.unop) :=
  mapTrees_inverse collapse_square.w _ _ _

/-- Composition in the identity display follows the supplied base line. -/
def follow (W : Ordinary.{u}) : Composition (𝟙 W) where
  comp L _ _ := L.atEnd true

theorem follow_lawful (W : Ordinary.{u}) : (follow W).Lawful where
  over _ _ _ := rfl
  full {_} _ _ b {_ _} x h := (b.over x h (Cube.endpoint _ true)).symm
  uniform _ _ _ _ := rfl

/-- The tree on a full face is unchanged even for an empty patch,
which has no leaves to witness the parameter. -/
theorem transport_fixed {P W : Ordinary.{u}} (L : Line P W) (φ : Extent P)
    (h : L.Fixed φ) (t : P ⟶ trees (𝟙 W)) (ht : t ≫ baseMap (𝟙 W) = L.atEnd false)
    (hf : φ.Full) :
    ((follow W).transport.onTrees (Composition.transport_lawful (follow_lawful W))).go
      L φ h t ht = t :=
  (Transport.onTrees_lawful _ (Composition.transport_lawful (follow_lawful W))).full _ _ _ _ _ hf

/-- Restrict to the vertex at which the side becomes total. -/
theorem newly_total {P W : Ordinary.{u}} {L : Line P W} {φ : Extent P}
    (b : Box (baseMap (𝟙 W)) L φ) (x : Value P zero one)
    (h : φ.val x = Face.atom 0 false) :
    let y := move x (𝟙 zero) toZero
    ¬ Face.Full (φ.val x) ∧ ∃ hy : Face.Full (φ.val y),
      move (W := trees (𝟙 W))
        (atLabel (((follow W).onTrees (follow_lawful W)).comp L φ b) x) (𝟙 zero) toZero =
        b.tube y hy (Cube.endpoint _ true) := by
  intro y
  have hy : Face.Full (φ.val y) := by
    unfold y
    rw [← φ.natural, h]
    rfl
  refine ⟨by rw [h]; exact Bool.false_ne_true, hy, ?_⟩
  exact (label_move _ x _ _).symm.trans
    ((Composition.onTrees_lawful _ (follow_lawful W)).full L φ b y hy)

abbrev segment : Ordinary.{0} :=
  constantMode.inverseImage.obj (Cubical.Presheaf.representable ⟨1⟩)

def dimension : Coordinate segment where
  val x := x.down
  natural _ _ _ := rfl

def moving : Line segment segment where
  val _ r := ⟨r⟩
  natural _ _ _ _ := rfl

def leafBox : Box (baseMap (𝟙 segment)) moving (dimension.wall false) where
  cap := moving.atEnd false ≫ includeLeaf (𝟙 segment)
  start := rfl
  tube {X I} _ _ r := atLabel (includeLeaf (𝟙 segment)) (X := X) (I := I) ⟨r⟩
  over _ _ _ := rfl
  natural {X _ I _} _ _ r f k _ :=
    (label_move (includeLeaf (𝟙 segment)) (X := X) (I := I) ⟨r⟩ f k).symm
  bottom _ _ := rfl

theorem moving_boundary :
    let x : Value segment zero one := ⟨𝟙 _⟩
    let y := move x (𝟙 zero) toZero
    ¬ Face.Full ((dimension.wall false).val x) ∧
      ∃ hy : Face.Full ((dimension.wall false).val y),
      move (W := trees (𝟙 segment))
        (atLabel (((follow segment).onTrees (follow_lawful segment)).comp _ _ leafBox) x)
          (𝟙 zero) toZero =
        leafBox.tube y hy (Cube.endpoint _ true) :=
  newly_total leafBox ⟨𝟙 _⟩ rfl

open CategoryTheory.Limits

def keepLabel {A W : Ordinary.{u}} (π : A ⟶ W) : Transport π where
  go _ _ _ a _ := a

theorem keepLabel_lawful {A W : Ordinary.{u}} (π : A ⟶ W) (h : IsTerminal W) :
    (keepLabel π).Lawful where
  over _ _ _ _ _ := h.hom_ext _ _
  full _ _ _ _ _ _ := rfl
  uniform _ _ _ _ _ _ := rfl

/-- Over the terminal base, arbitrary labels suffice. -/
def closedComposition {A W : Ordinary.{u}} (π : A ⟶ W) (h : IsTerminal W) :
    Composition (baseMap π) :=
  ((keepLabel π).onTrees (keepLabel_lawful π h)).composeTrees
    (Transport.onTrees_lawful _ (keepLabel_lawful π h))

theorem closedComposition_lawful {A W : Ordinary.{u}} (π : A ⟶ W) (h : IsTerminal W) :
    (closedComposition π h).Lawful :=
  Transport.composeTrees_lawful _ (Transport.onTrees_lawful _ (keepLabel_lawful π h))

open Cubical.Presheaf
open CartesianHigherSeparation (Two nontrivial nontrivial_ne_one)
open SmoothPointFilling (base readArrow read_chosen)
open SmoothPointPatch (nerve)

abbrev nerveProjection := StageFilling.delta (terminalSub nerve)

def nerveFiber : GroupNerve.family Two base ≅ fiberAt nerveProjection (op point) where
  hom := {
    app x := TypeCat.ofHom fun a => ⟨a, show (PUnit.unit : PUnit) = x.val from Subsingleton.elim _ _⟩
    naturality _ _ _ := rfl }
  inv := {
    app _ := TypeCat.ofHom Subtype.val
    naturality _ _ _ := rfl }

def constantNerve (g : Two) : StageFilling nerveProjection :=
  StageFilling.constant (terminalSub nerve)
    ((GroupNerve.chosenFilling g base).transport nerveFiber)
    (Filling.transport_lawful _ _ (GroupNerve.chosenFilling_lawful g base))

theorem preserved_choice (g : Two) :
    readArrow (((constantNerve g).op zero).transport nerveFiber.symm) = g :=
  read_chosen g

theorem distinct_at_empty :
    (constantNerve 1).op zero ≠ (constantNerve nontrivial).op zero := by
  intro e
  have h := congrArg (fun F => readArrow (F.transport nerveFiber.symm)) e
  exact nontrivial_ne_one ((preserved_choice _).symm.trans (h.symm.trans (preserved_choice _)))

theorem tree_filling (g : Two) (X : Siteᵒᵖ) :
    ((constantNerve g).onTrees.op X).Lawful := (constantNerve g).onTrees.lawful X

theorem recover_moving :
    let F := (follow segment).onTrees (follow_lawful segment)
    let hF := Composition.onTrees_lawful _ (follow_lawful segment)
    (F.toStages hF).compose.comp moving (dimension.wall false) leafBox =
      F.comp moving (dimension.wall false) leafBox := by
  intro F hF
  rw [Composition.recover]

end Examples.SmoothIndexedTree
