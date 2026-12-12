import SquareKit.Internal.Cubical.SmoothPatchInput

/-! Maps on the presheaves of patch and inverse inputs induce dependent patch data. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite IndexedTree
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} {M W A : Ordinary.{u}} {π : A ⟶ W}
  {q : M ⟶ trees π}

namespace IndexedTree
abbrev patchBase (q : M ⟶ trees π) : PatchInput.all (q ≫ baseMap π) ⟶ trees π :=
  PatchInput.postMap (α := q) (q := baseMap π) rfl ≫ PatchInput.apply (treePatching π)
abbrev inverseBase (q : M ⟶ trees π) : Line (Covered.all M) (trees π) :=
  Covered.inverseLine q (treePatching π)

structure PatchLift (q : M ⟶ trees π) where
  patch : PatchInput.all (q ≫ baseMap π) ⟶ M
  patch_over : patch ≫ q = patchBase q
  inverse : Line (Covered.all M) M
  inverse_over : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (x : Covered M X I) (r),
    atLabel q (inverse.val x r) = (inverseBase q).val x r
  zero : inverse.atEnd false = Covered.unitMap (q ≫ baseMap π) ≫ patch
  one : inverse.atEnd true = Covered.forget M

def PatchLift.patching (D : PatchLift q) : Patching (Projection.ofMap (q ≫ baseMap π)) where
  patch hs w d hd := atLabel D.patch ⟨_, hs, w, d, hd⟩
  patch_over {X I S} hs w d hd := by
    let x : PatchInput (q ≫ baseMap π) X I := ⟨S,hs,w,d,hd⟩
    exact congrArg (fun a : PatchInput.all (q ≫ baseMap π) ⟶ trees π => (atLabel a x).base) D.patch_over
  patch_move hs w d hd f k := by
    let x : PatchInput (q ≫ baseMap π) _ _ := ⟨_,hs,w,d,hd⟩
    exact (label_move D.patch x f k).symm.trans (congrArg (atLabel D.patch) (PatchInput.move_eq x f k))
  inverse S hs m r := D.inverse.val ⟨S,hs,m⟩ r
  inverse_over S hs m r := (congrArg Total.base (D.inverse_over ⟨S,hs,m⟩ r)).trans
    (IndexedTree.inverse_over hs (atLabel q m) r)
  zero S hs m := congrArg (fun a : Covered.all M ⟶ M => atLabel a ⟨S,hs,m⟩) D.zero
  one S hs m := congrArg (fun a : Covered.all M ⟶ M => atLabel a ⟨S,hs,m⟩) D.one
  inverse_move S hs m r f k :=
    (D.inverse.natural ⟨S,hs,m⟩ r f k).trans (congrArg (fun y => D.inverse.val y (Cube.comp k.unop r))
      (Covered.move_eq ⟨S,hs,m⟩ f k))

def PatchLift.dependent (D : PatchLift q) : DependentPatch q where
  toPatching := D.patching
  on_patch {X I S} hs w d hd := by
    let x : PatchInput (q ≫ baseMap π) X I := ⟨S,hs,w,d,hd⟩
    exact congrArg (fun a : PatchInput.all (q ≫ baseMap π) ⟶ trees π => (atLabel a x).tree) D.patch_over
  on_inverse S hs m r h0 h1 := by
    refine (congrArg Total.tree (D.inverse_over ⟨S,hs,m⟩ r)).trans ?_
    change (IndexedTree.inverse S hs (atLabel q m) r).tree = _
    simp only [IndexedTree.inverse, h0, h1, ↓reduceDIte]
end IndexedTree
end SquareKit.Cubical.SmoothModes
