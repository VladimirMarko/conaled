import SquareKit.Internal.Cubical.SmoothPatchRebase
import SquareKit.Internal.Cubical.SmoothPatchLift

/-! At a common level, ordinary patching and lawful composition
on a motive suffice for dependent elimination on trees. -/
set_option warningAsError true
noncomputable section
set_option autoImplicit false
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite IndexedTree
universe u
variable {I J : Cubeᵒᵖ} {X Y : Siteᵒᵖ} {M W A P : Ordinary.{u}} {p : M ⟶ W} {q : A ⟶ M}
namespace PathStart
variable {K H : Line P A} {L : Line P M}

theorem change_end {F : HomogeneousOp q} (hF : F.Lawful)
    (hK : K.Above q L) (hH : H.Above q (Line.const (L.atEnd true)))
    (e : K.atEnd true = H.atEnd false) :
    ∃ J : Line P A, J.Above q L ∧ J.atEnd false = K.atEnd false ∧ J.atEnd true = H.atEnd true := by
  have h : K.reverse.Above q L.reverse := fun x r => hK x (Chain.reverse r)
  have v : H.Above q (Line.const (L.reverse.atEnd false)) := by
    rw [Line.reverse_atEnd]
    exact hH
  have s := e.symm.trans (K.reverse_atEnd false).symm
  let T := changeStart K.reverse H F h v s
  refine ⟨T.reverse, ?_, (T.reverse_atEnd false).trans ?_, (T.reverse_atEnd true).trans ?_⟩
  · intro X I x r
    exact (above _ _ h v s hF x (Chain.reverse r)).trans (congrArg (L.val x) (Chain.reverse_reverse r))
  · exact (one _ _ h v s hF).trans (K.reverse_atEnd true)
  · exact zero _ _ h v s hF
end PathStart

namespace IndexedTree
variable {D : Ordinary.{u}} {π : D ⟶ W} {r : A ⟶ trees π}

theorem patchLift_of_patching (H : Patching (Projection.ofMap r)) {F : Composition r} (hF : F.Lawful) :
    Nonempty (PatchLift r) := by
  let R := treePatching π
  obtain ⟨b,K,hb,hK,e₀,e₁⟩ := PatchInput.lift R hF
  let a := PatchInput.totalPatch H R hb
  have h : a ≫ r = patchBase r := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    exact PatchInput.eval_over H _ _ (PatchInput.target_eq R hb x)
  have v : (Covered.inverseLine (𝟙 A) H).Above r (Line.const ((Covered.inverseLine r R).atEnd true)) := by
    intro X I x s
    exact (H.inverse_over _ _ x.val s).trans (R.one _ _ (atLabel r x.val)).symm
  obtain ⟨J,hJ,j₀,j₁⟩ := PathStart.change_end (Composition.homogeneous_lawful hF)
    (PatchInput.totalLine_over H R hK) v (PatchInput.totalLine_one H R hK e₁)
  refine ⟨a,h,J,hJ,j₀.trans (PatchInput.totalLine_zero H R hb hK e₀),j₁.trans ?_⟩
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  exact H.one x.sieve x.covers x.val

/-- Choose one dependent patch for this motive and use it throughout the fold. -/
def localPatch (H : Patching (Projection.ofMap r)) {F : Composition r} (hF : F.Lawful) :
    DependentPatch r :=
  (Classical.choice (patchLift_of_patching H hF)).dependent

/-- Extend a section from leaves, with strict computation there. -/
def extendLocal (H : Patching (Projection.ofMap r)) {F : Composition r} (hF : F.Lawful)
    (a : D ⟶ A) (ha : a ≫ r = includeLeaf π) : trees π ⟶ A :=
  (localPatch H hF).extend a ha hF

theorem extendLocal_leaf (H : Patching (Projection.ofMap r)) {F : Composition r} (hF : F.Lawful)
    (a : D ⟶ A) (ha : a ≫ r = includeLeaf π) :
    includeLeaf π ≫ extendLocal H hF a ha = a := rfl

theorem extendLocal_section (H : Patching (Projection.ofMap r)) {F : Composition r} (hF : F.Lawful)
    (a : D ⟶ A) (ha : a ≫ r = includeLeaf π) :
    extendLocal H hF a ha ≫ r = 𝟙 _ :=
  (localPatch H hF).extend_section a ha hF

end IndexedTree
end SquareKit.Cubical.SmoothModes
