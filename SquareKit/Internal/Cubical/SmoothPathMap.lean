import SquareKit.Internal.Cubical.SmoothVerticalPatch

/-! Action of a commuting square on sections' paths. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Vertical
open CategoryTheory Limits IndexedTree
universe u
variable {M N W V : Ordinary.{u}} {p : M ⟶ W} {q : N ⟶ V}
    {a : Bool → (W ⟶ M)} {b : Bool → (V ⟶ N)}
    {m : M ⟶ N} {σ : W ⟶ V} (h : m ≫ q = p ≫ σ) (k : ∀ j, a j ≫ m = σ ≫ b j)

include h in
theorem map_above : ((eval (𝟙 (paths p a))).post m).Above q (Line.const (proj p a ≫ σ)) := by
  intro X I z j
  exact (congrArg (fun f => atLabel f ((eval (𝟙 (paths p a))).val z j)) h).trans
    (congrArg (atLabel σ) (eval_above (𝟙 (paths p a)) z j))

include k in
theorem map_end (j) : ((eval (𝟙 (paths p a))).post m).atEnd j = (proj p a ≫ σ) ≫ b j := by
  change (eval (𝟙 (paths p a))).atEnd j ≫ m = _
  rw [eval_end, Category.id_comp, Category.assoc, k, Category.assoc]

def pathMap (h : m ≫ q = p ≫ σ) (k : ∀ j, a j ≫ m = σ ≫ b j) : paths p a ⟶ paths q b :=
  abstractPath (proj p a ≫ σ) _ (map_above (a := a) h) (map_end (p := p) k)

theorem pathMap_over : pathMap h k ≫ proj q b = proj p a ≫ σ := rfl

theorem pathMap_eval {P : Ordinary.{u}} (z : P ⟶ paths p a) :
    eval (z ≫ pathMap h k) = (eval z).post m :=
  congrArg (fun L => Line.reindex L z) (eval_abstractPath _ _ (map_above (a := a) h) (map_end k))

theorem pathMap_cancel {m' : N ⟶ M} {σ' : V ⟶ W}
    (h' : m' ≫ p = q ≫ σ') (k' : ∀ j, b j ≫ m' = σ' ≫ a j)
    (l : m ≫ m' = 𝟙 M) (r : σ ≫ σ' = 𝟙 W) :
    pathMap h k ≫ pathMap h' k' = 𝟙 _ := by
  apply paths_ext
  · rw [Category.assoc, pathMap_over, ← Category.assoc, pathMap_over, Category.assoc, r,
      Category.comp_id, Category.id_comp]
  · rw [pathMap_eval]
    change (eval (𝟙 (paths p a) ≫ pathMap h k)).post m' = _
    rw [pathMap_eval]
    change (eval (𝟙 (paths p a))).post (m ≫ m') = _
    rw [l]
    rfl

variable {q : N ⟶ W} {b : Bool → (W ⟶ N)}
    (e : M ≅ N) (l : e.hom ≫ q = p ≫ 𝟙 W) (g : ∀ j, a j ≫ e.hom = 𝟙 W ≫ b j)

theorem pathMap_iso : IsPullback (pathMap l g) (proj p a) (proj q b) (𝟙 W) := by
  have u : e.inv ≫ p = q ≫ 𝟙 W := by
    rw [Category.comp_id] at l
    rw [← l, Iso.inv_hom_id_assoc, Category.comp_id]
  have v (j) : b j ≫ e.inv = 𝟙 W ≫ a j := by
    rw [Category.id_comp, ← Category.id_comp (b j), ← g, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let : IsIso (pathMap l g) :=
    ⟨⟨pathMap u v, pathMap_cancel l g u v e.hom_inv_id (Category.comp_id _),
      pathMap_cancel u v l g e.inv_hom_id (Category.comp_id _)⟩⟩
  exact IsPullback.of_horiz_isIso ⟨pathMap_over l g⟩

end SquareKit.Cubical.SmoothModes.Vertical
