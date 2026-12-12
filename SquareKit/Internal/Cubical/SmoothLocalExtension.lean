import SquareKit.Internal.Cubical.SmoothPatchMaps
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
variable {q : A ⟶ M}

theorem Patching.compatible (R : Patching (Projection.ofMap p)) (H : Patching (Projection.ofMap q))
    {F : Composition q} (hF : F.Lawful) :
    ∃ (a : PatchInput.all (q ≫ p) ⟶ A) (J : Line (Covered.all A) A),
      a ≫ q = PatchInput.induced p q ≫ PatchInput.apply R ∧
      J.Above q (Covered.inverseLine q R) ∧ J.atEnd false = Covered.unitMap (q ≫ p) ≫ a ∧
      J.atEnd true = Covered.forget A := by
  obtain ⟨b, K, hb, hK, e₀, e₁⟩ := PatchInput.lift R hF
  let a := PatchInput.totalPatch H R hb
  have h : a ≫ q = PatchInput.induced p q ≫ PatchInput.apply R := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    exact PatchInput.eval_over H _ _ (PatchInput.target_eq R hb x)
  have v : (Covered.inverseLine (𝟙 A) H).Above q (Line.const ((Covered.inverseLine q R).atEnd true)) := by
    intro X I x s
    exact (H.inverse_over _ _ x.val s).trans (R.one _ _ (atLabel q x.val)).symm
  obtain ⟨J, hJ, j₀, j₁⟩ := PathStart.change_end (Composition.homogeneous_lawful hF)
    (PatchInput.totalLine_over H R hK) v (PatchInput.totalLine_one H R hK e₁)
  refine ⟨a, J, h, hJ, j₀.trans (PatchInput.totalLine_zero H R hb hK e₀), j₁.trans ?_⟩
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  exact H.one x.sieve x.covers x.val

theorem Patching.total_exists (R : Patching (Projection.ofMap p)) (H : Patching (Projection.ofMap q))
    {F : Composition q} (hF : F.Lawful) :
    ∃ K : Patching (Projection.ofMap (q ≫ p)),
      PatchInput.apply K ≫ q = PatchInput.induced p q ≫ PatchInput.apply R ∧
      (Covered.inverseLine (𝟙 A) K).Above q (Covered.inverseLine q R) := by
  obtain ⟨a, J, h, hJ, z, o⟩ := R.compatible H hF
  refine ⟨Patching.ofMaps a J ?_ ?_ z o, h, hJ⟩
  · rw [← Category.assoc, h]
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    let y := atLabel (PatchInput.induced p q) x
    exact R.patch_over y.covers y.base y.data y.over
  · intro X I x r
    exact (congrArg (atLabel p) (hJ x r)).trans (R.inverse_over _ _ _ _)

def Patching.total (R : Patching (Projection.ofMap p)) (H : Patching (Projection.ofMap q))
    {F : Composition q} (hF : F.Lawful) : Patching (Projection.ofMap (q ≫ p)) :=
  (R.total_exists H hF).choose

variable {D : Ordinary.{u}} {π : D ⟶ W} {r : A ⟶ trees π}

theorem patchLift_of_patching (H : Patching (Projection.ofMap r)) {F : Composition r} (hF : F.Lawful) :
    Nonempty (PatchLift r) := by
  obtain ⟨a, J, h, hJ, z, o⟩ := (treePatching π).compatible H hF
  exact ⟨a, h, J, hJ, z, o⟩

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
