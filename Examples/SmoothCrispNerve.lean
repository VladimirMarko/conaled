import Examples.SmoothExchangeSource
import Examples.SmoothFlatNerve
import SquareKit.Internal.Cubical.SmoothRaiseCode

/-! Evaluate the closed crisp input on the raised two-element group nerve.
Read the result back through the tree isomorphism at level zero. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothCrispNerve
open CategoryTheory Opposite SquareKit.Cubical SmoothModes IndexedTree Points Presheaf
open SmoothPointPatch (nerve)
open CartesianHigherSeparation (Two nontrivial)
open SmoothFlatNerve
open Mixed Decoding

abbrev liftN := raise.{0,1}
abbrev baseContext := (liftN.obj unitContext).obj here
abbrev projection : liftN.obj A ⟶ δ baseContext := liftN.map p
abbrev ops : LocalOperations projection :=
  (show LocalOperations p from ⟨_, filled 1, patch⟩).up

theorem small : SmallFibers.{1,0} projection :=
  SmallFibers.up.{0,0,1} (p := p) (fun {_ _} _ => small_self _)

abbrev endpoints : Bool → (δ baseContext ⟶ liftN.obj A) := fun j => liftN.map (ends j)

theorem over (j) : endpoints j ≫ projection = 𝟙 _ :=
  (liftN.map_comp _ _).symm.trans ((congrArg liftN.map (section_ends j)).trans (liftN.map_id _))

abbrev rule := Flat.Pair.instanceAt (classifyLocal small ops).square over Flat.Pair.localRule

abbrev image := Vertical.paths (Flat.display projection) (Flat.introEnds projection endpoints)

def generator : δ baseContext ⟶ Vertical.paths projection endpoints :=
  Vertical.abstractPath (𝟙 _) (((loop nontrivial).post send).up)
    (fun x _ => by cases x; rfl) (fun b =>
      (congrArg liftN.map (congrArg (· ≫ send) (loop_end nontrivial b))).trans
        (Category.id_comp _).symm)

def output := Flat.introMap (Vertical.proj projection endpoints) generator ≫ rule.forward

def lowerOutput : Line unitContext (Flat.space p) :=
  Line.lower.{0,1} (P := unitContext) (W := Flat.space p)
    ((Vertical.eval output).post (treeIso.{0,1} (Flat.raw.map p)).inv)

theorem observe : lowerOutput = Vertical.eval (result 1 nontrivial) := by
  erw [lowerOutput, output, Flat.Exchange.intro, result_eval]
  erw [generator, Vertical.eval_abstractPath]
  · apply Line.ext
    intro X I x r
    rfl
  · intro X I x r
    cases x
    rfl

theorem recoveries :
    let z := Flat.introMap (Vertical.proj projection endpoints) generator
    let y := output
    ∃ (L : Line (δ baseContext) (Flat.space (Vertical.proj projection endpoints)))
      (H : Line (δ baseContext) image),
      L.atEnd false = y ≫ rule.inverse.inv ∧ L.atEnd true = z ∧
      H.atEnd false = (y ≫ rule.inverse.inv) ≫ rule.forward ∧ H.atEnd true = y := by
  intro z y
  obtain ⟨L, _, u, v⟩ := rule.recover_input generator rfl
  refine ⟨L, rule.inverse.right.reindex y, u, v, ?_, ?_⟩
  · exact (congrArg (y ≫ ·) rule.inverse.right_start).trans (Category.assoc _ _ _).symm
  · exact (congrArg (y ≫ ·) rule.inverse.right_finish).trans (Category.comp_id _)

open HomotopyLevels RestrictedGroupNerveComparison.Pointed

abbrev based := Term.map inject (sourceUnit Two terminal)
abbrev loops := homogeneousPath family based based

def Observed (t : Term loops) : Prop :=
  ∀ (I : Cubeᵒᵖ) (r : Chain.Weight I), lowerOutput.val (X := here) (I := I) PUnit.unit r =
      (t.val (terminal.elementsMk I PUnit.unit)).val.val (𝟙 _) (ULift.up r)

theorem observes_generator : Observed (native nontrivial) := by
  intro I r
  rw [observe]
  exact observes 1 nontrivial I r

private theorem restrict (u : Term loops) {x y : terminal.Elements} (f : x ⟶ y)
    (r : (interval terminal).obj y) :
    (u.val x).val.val f r = (u.val y).val.val (𝟙 _) r := by
  have a := u.property f
  rw [← a]
  change _ = (u.val x).val.val (f ≫ 𝟙 _) r
  rw [Category.comp_id]

theorem separated {t : Term loops} (h : Observed t) :
    IsEmpty (Term (homogeneousPath _ (homogeneousRefl based) t)) := by
  have e : t = native nontrivial := by
    apply Term.ext
    intro x
    apply Subtype.ext
    apply PiElement.ext
    intro y f r
    have j := (h y.obj r.down).symm.trans (observes_generator y.obj r.down)
    exact (restrict t f r).trans (j.trans (restrict (native nontrivial) f r).symm)
  rw [e]
  exact nontrivial_image

open Flat StageFilling SmoothExchangeSource
abbrev square_code := (classifyLocal small ops).square
abbrev parameter := delta (Pair.classify localMap square_code over)
abbrev atGenerator := Pair.readCurried localMap (Pair.unpack localMap closed.{0}) parameter

theorem represented_output :
    EquivalenceSpace.Represents
      (Flat.source (Pair.display localMap) (Pair.ends localMap))
      (Flat.target (Pair.display localMap) (Pair.ends localMap))
      parameter atGenerator (Flat.source projection endpoints) (Flat.target projection endpoints)
      rule.forward (Pair.left square_code over) (Pair.right square_code over) := by
  rw [atGenerator, closed_eq]
  exact Pair.represents square_code over Pair.localRule tupleTerm represented

/-- A square in the tree object with both transverse edges fixed at the basepoint. -/
structure Surface where
  val : ∀ {I : Cubeᵒᵖ}, Chain.Weight I → Chain.Weight I → B.obj I
  natural : ∀ {I J} (k : I ⟶ J) (s r : Chain.Weight I),
    B.map k (val s r) = val (Cube.comp k.unop s) (Cube.comp k.unop r)
  edge : ∀ {I} (s : Chain.Weight I) (b), val s (Cube.endpoint _ b) =
    based.val (terminal.elementsMk I PUnit.unit)

def Surface.line (S : Surface) : Term (reindex loops (Presheaf.projection (interval terminal))) where
  val x := ⟨{
    val := fun f r => S.val (Cube.comp f.hom.unop x.val.snd.down) r.down
    naturality := by
      intro y z f g r
      refine (S.natural g.hom (Cube.comp f.hom.unop x.val.snd.down) r.down).trans ?_
      exact congrArg (fun t => S.val t (Cube.comp g.hom.unop r.down))
        (Category.assoc g.hom.unop f.hom.unop x.val.snd.down).symm
  }, fun f => ⟨S.edge _ false, S.edge _ true⟩⟩
  property := by
    intro x y f
    apply Subtype.ext
    apply PiElement.ext
    intro z g r
    have h : Cube.comp f.hom.unop x.val.snd.down = y.val.snd.down :=
      congrArg (fun v : (total (interval terminal)).obj y.obj =>
        (show Chain.Weight y.obj from v.snd.down)) f.map_val
    exact congrArg (fun t => S.val t r.down)
      ((Category.assoc g.hom.unop f.hom.unop x.val.snd.down).trans
        (congrArg (Cube.comp g.hom.unop) h))

theorem no_surface (S : Surface)
    (start : ∀ I r, S.val (I := I) (Cube.endpoint _ false) r =
      based.val (terminal.elementsMk I PUnit.unit))
    (finish : ∀ I r, S.val (I := I) (Cube.endpoint _ true) r =
      lowerOutput.val (X := here) (I := I) PUnit.unit r) : False := by
  apply nontrivial_image.false
  apply pathLam S.line
  · apply Term.ext
    intro x
    apply Subtype.ext
    apply PiElement.ext
    intro y f r
    change S.val (Cube.comp f.hom.unop (Cube.endpoint _ false)) r.down = based.val y
    rw [Cube.comp_endpoint]
    exact start y.obj r.down
  · apply Term.ext
    intro x
    apply Subtype.ext
    apply PiElement.ext
    intro y f r
    change S.val (Cube.comp f.hom.unop (Cube.endpoint _ true)) r.down =
      ((native nontrivial).val x).val.val f r
    rw [Cube.comp_endpoint, finish, observes_generator y.obj r.down]
    exact (restrict (native nontrivial) f r).symm

abbrev point (I : Cubeᵒᵖ) : Value (δ baseContext) here I := ULift.up PUnit.unit

def projectAt {I : Cubeᵒᵖ} (v : Value (Flat.space projection) here I) : B.obj I :=
  (atLabel (treeIso.{0,1} (Flat.raw.map p)).inv v).down

def readSquare (H : Line (δ baseContext) image) : Surface where
  val {I} s r := projectAt ((H.val (point I) s).eval r)
  natural {I J} k s r := by
    have a := Vertical.Path.eval_move (H.val (point I) s) r (𝟙 here) k
    rw [H.natural] at a
    have d := label_move (treeIso.{0,1} (Flat.raw.map p)).inv
      ((H.val (point I) s).eval r) (𝟙 here) k
    erw [a, Vertical.move_cube (X := here) (A := liftN.obj (Flat.space p))] at d
    exact congrArg ULift.down d.symm
  edge {I} s b := by
    change projectAt ((H.val (point I) s).eval (Cube.endpoint _ b)) = _
    erw [Vertical.Path.eval, Vertical.Path.boundary]
    cases (H.val (point I) s).base
    rfl

theorem no_line (H : Line (δ baseContext) image)
    (e : Vertical.eval (H.atEnd false) = Line.const (Flat.introMap projection (endpoints false)))
    (f : H.atEnd true = output) : False := by
  apply no_surface (readSquare H)
  · intro I r
    exact congrArg (fun L => projectAt (Line.val L (point I) r)) e
  · intro I r
    exact congrArg (fun m => projectAt ((Vertical.eval m).val (point I) r)) f

end Examples.SmoothCrispNerve
