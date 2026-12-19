import SquareKit.Internal.Cubical.SmoothInverseChange
import SquareKit.Internal.Cubical.SmoothDisplayCode
import SquareKit.Internal.Cubical.SmoothLocalLifting

/-! Extend both maps of a fiberwise equivalence and the two specified
homotopies along a local lifting map. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.LocalLifting
open CategoryTheory Limits IndexedTree
universe u
variable {A B W X Y V : Ordinary.{u}} {p : A ⟶ W} {q : B ⟶ W} {r : X ⟶ V} {s : Y ⟶ V}
    {a : X ⟶ A} {b : Y ⟶ B} {i : V ⟶ W} (h : LocalLifting i)
    (l : IsPullback a r p i) (k : IsPullback b s q i)
    (P : LocalOperations p) (Q : LocalOperations q)

include h l k P Q in
theorem extend_map {f : X ⟶ Y} (e : f ≫ s = r) :
    ∃ F : A ⟶ B, F ≫ q = p ∧ f ≫ b = a ≫ F := by
  have w : (f ≫ b) ≫ q = a ≫ p := by rw [Category.assoc, k.w, ← Category.assoc, e, l.w]
  obtain ⟨F, v, u⟩ := LocalLifting.lift (h.base_change l P.lawful) Q.patch Q.lawful _ _ w
  exact ⟨F, u, v.symm⟩

include h l P in
theorem extend_recovery {f : X ⟶ X} {F : A ⟶ A} (w : F ≫ p = p) (e : f ≫ a = a ≫ F)
    {L : Line X X} (u : L.Above r (Line.const r))
    (v : L.atEnd false = f) (z : L.atEnd true = 𝟙 _) :
    ∃ H : Line A A, H.Above p (Line.const p) ∧ H.atEnd false = F ∧
      H.atEnd true = 𝟙 _ ∧ L.post a = H.reindex a := by
  have m : (L.post a).Above p (Line.const (a ≫ p)) := by
    intro Z I x t
    rw [l.w]
    exact (congrArg (fun g => atLabel g (L.val x t)) l.w).trans (congrArg (atLabel i) (u x t))
  obtain ⟨H, o, x, y, g⟩ := LocalLifting.line (h.base_change l P.lawful) P.patch P.lawful w
    (Category.id_comp _) _ m ((congrArg (· ≫ a) v).trans e)
    ((congrArg (· ≫ a) z).trans ((Category.id_comp _).trans (Category.comp_id _).symm))
  exact ⟨H, o, x, y, g.symm⟩

include h l k P Q in
/-- A specified extension of the inverse fixes the backward map. Extend
the forward map and both specified recovery lines relative to it. -/
theorem extend_with {f : X ⟶ Y} (v : VerticalInverse r s f)
    {G : B ⟶ A} (t : G ≫ p = q) (d : v.inv ≫ a = b ≫ G) :
    ∃ (F : A ⟶ B) (w : VerticalInverse p q F), w.Restricts v a b ∧ w.inv = G := by
  obtain ⟨F, u, e⟩ := extend_map h l k P Q v.over
  have m : (f ≫ v.inv) ≫ a = a ≫ F ≫ G := by rw [Category.assoc, d, ← Category.assoc, e, Category.assoc]
  have n : (v.inv ≫ f) ≫ b = b ≫ G ≫ F := by rw [Category.assoc, e, ← Category.assoc, d, Category.assoc]
  obtain ⟨L, o, x, y, left⟩ := extend_recovery h l P
    (by rw [Category.assoc, t, u] : (F ≫ G) ≫ p = p) m v.left_over v.left_start v.left_finish
  obtain ⟨R, a', b', c', right⟩ := extend_recovery h k Q
    (by rw [Category.assoc, u, t] : (G ≫ F) ≫ q = q) n v.right_over v.right_start v.right_finish
  exact ⟨F, ⟨u, G, t, L, o, x, y, R, a', b', c'⟩, ⟨e, d, left, right⟩, rfl⟩

include h l k P Q in
theorem extend_inverse {f : X ⟶ Y} (v : VerticalInverse r s f) :
    ∃ (F : A ⟶ B) (w : VerticalInverse p q F), w.Restricts v a b := by
  obtain ⟨G, t, d⟩ := extend_map h k l Q P v.inv_over
  obtain ⟨F, w, o, _⟩ := extend_with h l k P Q v t d
  exact ⟨F, w, o⟩

end SquareKit.Cubical.SmoothModes.LocalLifting
