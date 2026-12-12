import SquareKit.Internal.Cubical.SmoothPathStart
import SquareKit.Internal.Cubical.SmoothPatchInput

/-! Package natural patch and inverse maps as pointwise operations. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite IndexedTree
universe u
variable {M W : Ordinary.{u}} {p : M ⟶ W}

def PatchInput.projection (p : M ⟶ W) : PatchInput.all p ⟶ W :=
  transformation (P := PatchInput.all p) (W := W) (fun x => x.base)
    (fun x f k => congrArg PatchInput.base (PatchInput.move_eq x f k).symm)

def IndexedTree.Patching.ofMaps (m : PatchInput.all p ⟶ M) (K : Line (Covered.all M) M)
    (h : m ≫ p = PatchInput.projection p)
    (k : K.Above p (.const (Covered.forget M ≫ p)))
    (z : K.atEnd false = Covered.unitMap p ≫ m)
    (o : K.atEnd true = Covered.forget M) : Patching (Projection.ofMap p) where
  patch hs w d hd := atLabel m ⟨_,hs,w,d,hd⟩
  patch_over hs w d hd := congrArg (fun t : PatchInput.all p ⟶ W => atLabel t ⟨_,hs,w,d,hd⟩) h
  patch_move hs w d hd f l := by
    let x : PatchInput p _ _ := ⟨_,hs,w,d,hd⟩
    exact (label_move m x f l).symm.trans (congrArg (atLabel m) (PatchInput.move_eq x f l))
  inverse S hs x r := K.val ⟨S,hs,x⟩ r
  inverse_over S hs x r := k ⟨S,hs,x⟩ r
  zero S hs x := congrArg (fun d : Covered.all M ⟶ M => atLabel d ⟨S,hs,x⟩) z
  one S hs x := congrArg (fun d : Covered.all M ⟶ M => atLabel d ⟨S,hs,x⟩) o
  inverse_move S hs x r f l := by
    let a : Covered M _ _ := ⟨S,hs,x⟩
    exact (K.natural a r f l).trans (congrArg (fun y => K.val y _) (Covered.move_eq a f l))

end SquareKit.Cubical.SmoothModes
