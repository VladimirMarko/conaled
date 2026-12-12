import SquareKit.Internal.Cubical.SmoothTubeComposition
import SquareKit.Internal.Cubical.SmoothTreeEvaluation
import SquareKit.Internal.Cubical.SmoothTreeHcomp

/-! Recover the original trees by evaluation and package same-level folds as maps. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite
universe u
namespace IndexedTree
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ}
variable {A W : Ordinary.{u}} {π : A ⟶ W}

variable {N : Ordinary.{u}} {p : N ⟶ W}
def Algebra.foldMap (B : Algebra π (Projection.ofMap p)) : trees π ⟶ N :=
  transformation (P := trees π) (W := N) (fun t => B.fold t)
    (fun t f k => (B.fold_move t f k).trans (congrArg B.fold (Total.move_eq t f k).symm))

theorem Algebra.foldMap_over (B : Algebra π (Projection.ofMap p)) :
    B.foldMap ≫ p = baseMap π := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro t
  exact B.fold_over t

/-- Supply the branch, patching and a uniform homogeneous operation separately. -/
def algebraOfPatch (R : Patching (Projection.ofMap p)) (a : A ⟶ N) (ha : a ≫ p = π)
    {F : HomogeneousOp p} (hF : F.Lawful) : Algebra π (Projection.ofMap p) where
  toPatching := R
  leaf x := atLabel a x
  leaf_over x := congrArg (fun v => atLabel v x) ha
  leaf_move x f k := (label_move a x f k).symm
  hcomp _ _ _ ht := ht.finish F
  hcomp_over _ _ _ ht := ht.finish_over hF
  full _ _ _ ht f k e := ht.finish_full hF f k e
  partial_move _ _ _ ht f k _ := ht.finish_move hF f k

def treePatching (π : A ⟶ W) : Patching (Projection.ofMap (baseMap π)) where
  patch hs w d hd := patch hs w d (PatchOver.map (p := baseMap π) hd)
  patch_over _ _ _ _ := rfl
  patch_move hs w d hd f k := by
    rw [Total.move_eq]
    rfl
  inverse S hs m r := inverse S hs m r
  inverse_over _ hs m r := inverse_over hs m r
  zero _ hs m := inverse_zero hs m
  one _ hs m := inverse_one hs m
  inverse_move _ hs m r f k := by
    exact (Total.move_eq _ _ _).trans ((inverse_restrict hs m r f k).trans
      (congrArg (fun t => inverse _ _ t _) (Total.move_eq m f k).symm))

def treeAlgebra (π : A ⟶ W) : Algebra π (Projection.ofMap (baseMap π)) :=
  algebraOfPatch (treePatching π) (includeLeaf π) (leaf_over π) (treeOp_lawful π)

open StageBox

theorem TubeOver.finish_tree {ψ : Face.Carrier I.unop.dimension} {m : Total π X I}
    {t : TubeBranches (Value (trees π)) X (I := I) ψ}
    (ht : TubeOver (Projection.ofMap (baseMap π)) m t) (h : ¬ Face.Full ψ) :
    (ht.finish (treeOp π)).tree = .hcomp ψ h m.tree
      (fun {_} k hk {_} f r => (t k hk f r).tree) := by
  change (Homogeneous.result ht.box (origin X I)).tree = _
  have n : ¬ Face.Full ((face.{u} (X := X) (I := I) ψ).val (origin X I)) := h
  simp only [Homogeneous.result, n, ↓reduceDIte]
  refine Raw.hcomp_ext rfl ?_ ?_
  · exact congrArg Total.tree (observe_origin (M := trees π) m)
  · intro J k hk hl Y f r
    unfold Homogeneous.sides
    have eq : ∀ (z : Value (probe.{u} X I) Y J) (hz : Face.Full ((face (I := I) ψ).val z)),
        z = (f, ⟨k.unop⟩) → (ht.box.tube z hz r).tree = (t k hl f r).tree := by
      rintro _ _ rfl
      rfl
    exact eq _ _ (move_origin f k)

def Projection.identity (M : Ordinary.{u}) : Projection M M where
  get x := x
  natural _ _ _ := rfl

theorem treeAlgebra_displays (π : A ⟶ W) :
    (treeAlgebra π).Displays (Projection.identity _) where
  base _ := rfl
  leaf _ := rfl
  patch _ _ _ _ := rfl
  linv S hs m r h0 h1 := by
    change (inverse S hs m r).tree = _
    simp only [inverse, h0, h1, ↓reduceDIte]
    rfl
  hcomp h _ _ ht := ht.finish_tree h

theorem fold_treeAlgebra (t : Total π X I) : (treeAlgebra π).fold t = t :=
  (treeAlgebra_displays π).section_fold t

end IndexedTree
end SquareKit.Cubical.SmoothModes
