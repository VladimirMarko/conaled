import SquareKit.Internal.Cubical.SmoothPointInduction
import SquareKit.Internal.Cubical.SmoothCrispRule

/-! Extend a section of a varying mixed motive on the crisp points of a tree. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Points
open CategoryTheory IndexedTree Presheaf StageFilling
universe u
variable {A W M D : Ordinary.{u}} {π : A ⟶ W} {q : M ⟶ D}
    {F : Composition q} (hF : F.Lawful)
    {a : δ (A.obj here) ⟶ M} {v : δ ((trees π).obj here) ⟶ D}

include hF in
theorem mixed_lift (h : a ≫ q = Flat.raw.map (includeLeaf π) ≫ v) :
    ∃ t : δ ((trees π).obj here) ⟶ M,
      Flat.raw.map (includeLeaf π) ≫ t = a ∧ t ≫ q = v := by
  obtain ⟨t, l, r⟩ := lift π (a.app here) (v.app here)
    (p := q.app here) (NatTrans.congr_app h here) (Flat.Pair.stagesAt hF).compose_lawful
  refine ⟨delta t ≫ Flat.eval M, ?_, ?_⟩
  · erw [← Category.assoc]
    exact (congrArg (fun x => delta x ≫ Flat.eval M) l).trans (Flat.raw_eval a)
  · erw [Category.assoc, show Flat.eval M ≫ q = Flat.raw.map q ≫ Flat.eval D from
      (constantMode.adjunction.counit.naturality q).symm, ← Category.assoc]
    exact (congrArg (fun x => delta x ≫ Flat.eval D) r).trans (Flat.raw_eval v)
end SquareKit.Cubical.SmoothModes.Points
