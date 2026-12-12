import SquareKit.Internal.Cubical.SmoothDescendedTriangle

/-! Counit naturality for arbitrary maps of local displays over a change
of crisp context. The comparison fixes the entire original branch. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat
open CategoryTheory IndexedTree Points Presheaf StageFilling
universe u
variable {K L : Context.{u}} {A D : Ordinary.{u}} {p : A ⟶ δ K} {q : D ⟶ δ L}
    {x : A ⟶ D} {s : K ⟶ L} (h : x ≫ q = p ≫ delta s)
    (P : LocalOperations p) (Q : LocalOperations q)

include h in
theorem atPoint_over : x.app here ≫ q.app here = p.app here ≫ s := NatTrans.congr_app h here

def onMap : space p ⟶ space q := action (atPoint_over h)

theorem onMap_over : onMap h ≫ display q = display p ≫ delta s := action_over (atPoint_over h)
theorem onMap_box : box p ≫ onMap h = raw.map x ≫ box q := mapTrees_leaf (congrArg delta (atPoint_over h))

theorem exit_natural :
    ∃ H : Line (space p) D, H.Above q (Line.const (display p ≫ delta s)) ∧
      H.atEnd false = exit P ≫ x ∧ H.atEnd true = onMap h ≫ exit Q ∧
      H.reindex (box p) = Line.const (eval A ≫ x) := by
  have u : (exit P ≫ x) ≫ q = display p ≫ delta s := by
    erw [Category.assoc, h, ← Category.assoc, exit_over]
    rfl
  have v : (onMap h ≫ exit Q) ≫ q = display p ≫ delta s := by
    erw [Category.assoc, exit_over, onMap_over]
  have l : box p ≫ exit P ≫ x = eval A ≫ x := by erw [← Category.assoc, exit_box]
  have r : box p ≫ onMap h ≫ exit Q = eval A ≫ x := by
    erw [← Category.assoc, onMap_box, Category.assoc, exit_box]
    exact constantMode.adjunction.counit.naturality x
  refine LocalLifting.line (LocalLifting.leaf _) Q.patch Q.lawful u v _ ?_ l.symm r.symm
  erw [← u, ← l, ← Category.assoc]
  intro X I a b
  rfl
end SquareKit.Cubical.SmoothModes.Flat
