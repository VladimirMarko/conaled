import SquareKit.Internal.Cubical.SmoothExtentPart
import SquareKit.Internal.Cubical.SmoothPatchSquare
import SquareKit.Internal.Cubical.SmoothSumComposition

/-! Fill the projections indexing patch maps and their inverses.
The sieve is constant along every cubical line. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree
universe u
variable {M W P : Ordinary.{u}} {p : M ⟶ W} {F : Composition p}

namespace Covered
def replace (m : P ⟶ all W) (w : P ⟶ W) : P ⟶ all W :=
  transformation (P := P) (W := all W)
    (fun x => ⟨(atLabel m x).sieve, (atLabel m x).covers, atLabel w x⟩) (by
      intro X Y I J x f k
      rw [move_eq]
      refine Covered.ext ?_ (label_move w x f k).symm
      have l := congrArg (fun c : Covered W Y J => c.sieve)
        ((move_eq (atLabel m x) f k).symm.trans (label_move m x f k).symm)
      exact l)

def compose (W : Ordinary.{u}) : Composition (forget W) where
  comp L _ b := replace b.cap (L.atEnd true)

theorem compose_lawful (W : Ordinary.{u}) : (compose W).Lawful where
  over _ _ _ := rfl
  full {P} L φ b {X I} x h := by
    apply Covered.ext
    · let t : Line φ.part (all W) := {
        val y j := b.tube y.val y.property j
        natural y j f k := by
          erw [φ.part_move]
          exact b.natural _ _ _ _ _ _ }
      let y : Value φ.part X I := ⟨x, h⟩
      have e := PatchInput.sieve_line (t.post (unitMap (𝟙 W))) y
        (Cube.endpoint _ false) (Cube.endpoint _ true)
      exact (congrArg Covered.sieve (b.bottom x h).symm).trans e
    · exact (b.over x h _).symm
  uniform _ _ _ _ := rfl

theorem projection_lawful (hF : F.Lawful) :
    (Composition.total (compose M) hF).Lawful :=
  Composition.total_lawful (compose_lawful M) hF
end Covered

namespace PatchInput
def retain (p : M ⟶ W) : all p ⟶ Covered.all W :=
  transformation (P := all p) (W := Covered.all W) (fun x => ⟨x.sieve, x.covers, x.base⟩) (by
    intro X Y I J x f k
    erw [Covered.move_eq, move_eq]
    rfl)

instance retain_iso (W : Ordinary.{u}) : IsIso (retain (𝟙 W)) where
  out := ⟨Covered.unitMap (𝟙 W), by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    refine PatchInput.ext rfl rfl ?_
    intro J k Y Z f hf hg c hc
    exact (x.over k f hg c hc).symm, rfl⟩

theorem id_square (W : Ordinary.{u}) :
    IsPullback (retain (𝟙 W)) (projection (𝟙 W)) (Covered.forget W) (𝟙 W) :=
  IsPullback.of_horiz_isIso ⟨rfl⟩

def projectionComposition (hF : F.Lawful) : Composition (projection p) :=
  Composition.total (compose (𝟙 W) hF)
    (Composition.pull_lawful (Covered.compose_lawful W) (id_square W))

theorem projection_lawful (hF : F.Lawful) : (projectionComposition hF).Lawful :=
  Composition.total_lawful (compose_lawful (𝟙 W) hF)
    (Composition.pull_lawful (Covered.compose_lawful W) (id_square W))

end PatchInput
end SquareKit.Cubical.SmoothModes
