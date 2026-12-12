import Examples.SmoothIndexedTree
import SquareKit.Internal.Cubical.SmoothVerticalNative

/-! The generic dimension survives conversion to the native path family. -/
set_option warningAsError true
noncomputable section
set_option autoImplicit false
namespace Examples.SmoothVerticalPath
open CategoryTheory Opposite SquareKit SquareKit.Cubical SquareKit.Cubical.SmoothModes
open SmoothPresentationSite IndexedTree SmoothIndexedTree Vertical

abbrev unitBase : Ordinary.{0} := constantMode.inverseImage.obj Cubical.Presheaf.terminal
abbrev forget : SmoothIndexedTree.segment ⟶ unitBase := StageFilling.delta (Cubical.Presheaf.terminalSub _)

def edge : Line unitBase SmoothIndexedTree.segment where
  val _ r := ⟨r⟩
  natural _ _ _ _ := rfl

def sides (b : Bool) : unitBase ⟶ SmoothIndexedTree.segment := edge.atEnd b
theorem sections (b : Bool) : sides b ≫ forget = 𝟙 _ := rfl

def body : unitBase ⟶ paths forget sides :=
  abstractPath (𝟙 _) edge (by intro X I x s; rfl) (fun _ => rfl)

theorem at_dimension (X : Siteᵒᵖ) (I : Cubeᵒᵖ) (s : Chain.Weight I) :
    let x := (unitBase.obj X).elementsMk I PUnit.unit
    let p := (nativeIso sections X).hom.app x ⟨atLabel body (X := X) (I := I) PUnit.unit,rfl⟩
    (p.val.val (𝟙 x) ⟨s⟩).val.down = s := by
  intro x p
  change ((restrictPath (q := forget) (a := sides) (x := x)
    ⟨atLabel body (X := X) (I := I) PUnit.unit,rfl⟩ (𝟙 x)).eval s).down = s
  unfold restrictPath
  change (Path.eval (q := forget) (a := sides)
    (((paths forget sides).obj X).map (𝟙 I) (atLabel body (X := X) (I := I) PUnit.unit)) s).down = s
  rw [((paths forget sides).obj X).map_id]
  exact congrArg ULift.down (eval_intro (a := sides) (q := forget) (𝟙 _) edge
    (by intro X I x s; rfl) (fun _ => rfl) (X := X) (I := I) PUnit.unit s)

end Examples.SmoothVerticalPath
