import SquareKit.Internal.Cubical.SmoothFlatCounit
import SquareKit.Internal.Cubical.SmoothFlatInput
import Examples.SmoothTreeSeparation

/-! A loop in the codiscrete group nerve survives the actual Flat path comparison. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothFlatNerve
open CategoryTheory Opposite SquareKit.Cubical SmoothModes IndexedTree Points Presheaf
open SmoothPointPatch (nerve)
open SmoothIndexedTree (constantNerve)
open CartesianHigherSeparation (Two nontrivial)
open RestrictedGroupNerveComparison.Pointed

abbrev A := space nerve
abbrev p := toUnit A
abbrev send := assemble (P := δ nerve) (𝟙 nerve)

theorem square : IsPullback (𝟙 A) p (arrow (terminalSub nerve))
    (assemble (P := unitContext) (𝟙 terminal)) := by
  have unique (M : Ordinary.{0}) (f g : M ⟶ space terminal) : f = g := by
    apply (pointMode.adjunction.homEquiv M terminal).symm.injective
    exact (terminal_unique _).trans (terminal_unique _).symm
  let : IsIso (assemble (P := unitContext) (𝟙 terminal)) :=
    ⟨⟨toUnit _, rfl, unique _ _ _⟩⟩
  exact IsPullback.of_horiz_isIso ⟨unique _ _ _⟩

abbrev filled (g : Two) := Composition.pull_lawful
  (Points.compose_lawful _ (constantNerve g).compose_lawful) square
def patch := (Points.patching (terminalSub nerve)).pull square

def unit : unitContext ⟶ δ nerve :=
  StageFilling.delta (show terminal ⟶ nerve from {
    app I := TypeCat.ofHom fun x => (sourceUnit Two terminal).val (terminal.elementsMk I x)
    naturality _ _ _ := rfl })

def loop (g : Two) : Line unitContext (δ nerve) where
  val {X I} _ r := (sourceLoopLine Two terminal g).val
    ((total (interval terminal)).elementsMk I ⟨PUnit.unit, ULift.up r⟩)
  natural {X Y I J} _ r f k := by
    let x := (total (interval terminal)).elementsMk I ⟨PUnit.unit, ULift.up r⟩
    let y := (total (interval terminal)).elementsMk J ⟨PUnit.unit, ULift.up (Cube.comp k.unop r)⟩
    exact (sourceLoopLine Two terminal g).property (Functor.Elements.homMk (x := x) (y := y) k rfl)

theorem loop_end (g : Two) (b : Bool) : (loop g).atEnd b = unit := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  exact congrArg (fun t : Term (GroupNerve.family Two terminal) => t.val (terminal.elementsMk I PUnit.unit))
    (sourceLoopLine_endpoint Two terminal g b)

abbrev ends := fun _ : Bool => unit ≫ send
theorem section_ends (b) : ends b ≫ p = 𝟙 _ := rfl

def input (g : Two) : unitContext ⟶ Vertical.paths p ends :=
  Vertical.abstractPath (𝟙 _) ((loop g).post send) (fun _ _ => rfl)
    (fun b => (congrArg (· ≫ send) (loop_end g b)).trans (Category.id_comp _).symm)

abbrev E (g : Two) := Classical.choice (Flat.exchange (filled g) section_ends)
def result (g k : Two) := Flat.introMap (Vertical.proj p ends) (input k) ≫ (E g).forward

theorem result_eval (g k : Two) :
    Vertical.eval (result g k) = (onLine ((loop k).post send)).post (Flat.box p) := by
  have h : Vertical.eval (input k) = (loop k).post send := by
    unfold input
    erw [Vertical.eval_abstractPath]
    intro X I x r
    rfl
  rw [result, Flat.Exchange.intro, h]

open HomotopyLevels
abbrev B := (Flat.space p).obj here
abbrev family : Family terminal.{0} := Functor.Elements.π terminal ⋙ B
def inject : GroupNerve.family Two terminal ⟶ family :=
  Functor.whiskerLeft (Functor.Elements.π terminal) ((Flat.introMap p send).app here)

def recover (g : Two) : family ⟶ GroupNerve.family Two terminal :=
  Functor.whiskerLeft (Functor.Elements.π terminal)
    ((Flat.counit patch (filled g)).app here ≫ read nerve (𝟙 here))

theorem recovery (g : Two) : inject ≫ recover g = 𝟙 _ := by
  apply NatTrans.ext
  funext x
  apply ConcreteCategory.hom_ext
  intro z
  have m := Flat.beta patch (filled g) (B := nerve) send
  exact (congrArg (fun f => coord (atLabel f (X := here) (I := x.obj) z) (𝟙 here)) m).trans
    (coord_assemble (P := δ nerve) (𝟙 nerve) (I := x.obj) z (𝟙 here))

def native (k : Two) :=
  Term.map (pathMap inject (sourceUnit Two terminal) (sourceUnit Two terminal)) (sourceLoop Two terminal k)

theorem observes (g k : Two) (I : Cubeᵒᵖ) (r : Chain.Weight I) :
    (Vertical.eval (result g k)).val (X := here) (I := I) PUnit.unit r =
      ((native k).val (terminal.elementsMk I PUnit.unit)).val.val (𝟙 _) (ULift.up r) := by
  rw [result_eval]
  rfl

theorem nontrivial_image :
    IsEmpty (Term (homogeneousPath _ (homogeneousRefl (Term.map inject (sourceUnit Two terminal)))
      (native nontrivial))) := by
  rw [← SmoothTreeSeparation.mapped_loop_one]
  exact SmoothTreeSeparation.reflect_square inject (recover 1) (recovery 1) _ _ _ _
    SmoothTreeSeparation.source_separated

theorem recoveries (g : Two) :
    let z := Flat.introMap (Vertical.proj p ends) (input nontrivial)
    let y := result g nontrivial
    ∃ (L : Line unitContext (Flat.space (Vertical.proj p ends)))
      (H : Line unitContext (Vertical.paths (Flat.display p) (Flat.introEnds p ends))),
      L.atEnd false = y ≫ (E g).inverse.inv ∧ L.atEnd true = z ∧
      H.atEnd false = (y ≫ (E g).inverse.inv) ≫ (E g).forward ∧ H.atEnd true = y := by
  intro z y
  obtain ⟨L, _, u, v⟩ := (E g).recover_input (input nontrivial) rfl
  refine ⟨L, (E g).inverse.right.reindex y, u, v, ?_, ?_⟩
  · exact (congrArg (y ≫ ·) (E g).inverse.right_start).trans (Category.assoc _ _ _).symm
  · exact (congrArg (y ≫ ·) (E g).inverse.right_finish).trans (Category.comp_id _)
end Examples.SmoothFlatNerve
