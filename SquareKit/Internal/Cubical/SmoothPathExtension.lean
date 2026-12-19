import SquareKit.Internal.Cubical.SmoothPathResult

/-! Extend the line returned by a path-valued crisp induction across a
local lifting map, retaining its complete restriction and computation. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.AtType
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical Mixed
universe u
variable {A X L : Context.{u+1}} {a : A ⟶ L} {b : X ⟶ A} {x : A ⟶ X}
    (E : AtType a b x) {T D Y : Ordinary.{u+1}} {p : Y ⟶ D} {q : T ⟶ D}
    {m : Bool → (Y ⟶ T)} (e : Along q p m) (Q : LocalOperations q) (s : SmallFibers.{u+1,u} q)
    {i : δ X ⟶ Y} (t : LocalLifting i)

include e in
theorem on_leaf : Along q (i ≫ p) (fun k => i ≫ m k) :=
  ⟨fun k => (Category.assoc _ _ _).trans (congrArg (i ≫ ·) (e.over k))⟩

structure Extended (H : Line (δ A) T) (i : δ X ⟶ Y) where
  branch : PathResult E (on_leaf (i := i) e) Q s H
  line : Line Y T
  above : line.Above q (Line.const p)
  start : line.atEnd false = m false
  finish : line.atEnd true = m true
  restrict : line.reindex i = branch.line

include t in
theorem extend_path (H : Line (δ A) T) (v : H.Above q (Line.const (delta x ≫ i ≫ p)))
    (w : ∀ k, H.atEnd k = delta x ≫ i ≫ m k) : Nonempty (Extended E e Q s H i) := by
  obtain ⟨B⟩ := path_result E (on_leaf (i := i) e) Q s H v w
  obtain ⟨K, h, l, r, u⟩ := t.line Q.patch Q.lawful (e.over false) (e.over true)
    B.line B.above (B.endpoint false) (B.endpoint true)
  exact ⟨⟨B, K, h, l, r, u⟩⟩
end SquareKit.Cubical.SmoothModes.Crisp.AtType
