import SquareKit.Internal.Cubical.SmoothVerticalPatch
import SquareKit.Internal.Cubical.SmoothRaisedExtension

/-! Extend paths between sections of local families along leaves,
preserving the given path on leaves. -/
set_option warningAsError true
noncomputable section
set_option autoImplicit false
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory IndexedTree
universe u v

namespace Vertical
variable {A W P : Ordinary.{u}} {q : A ⟶ W} {a : Bool → (W ⟶ A)} {i : P ⟶ W}

theorem extend_line
    (lift : ∀ t : P ⟶ paths q a, t ≫ proj q a = i →
      ∃ d : W ⟶ paths q a, i ≫ d = t ∧ d ≫ proj q a = 𝟙 W)
    (L : Line P A) (h : L.Above q (Line.const i)) (e : ∀ b, L.atEnd b = i ≫ a b) :
    ∃ K : Line W A, K.Above q (Line.const (𝟙 W)) ∧ (∀ b, K.atEnd b = a b) ∧ K.reindex i = L := by
  obtain ⟨d,hd,hs⟩ := lift (abstractPath i L h e) rfl
  refine ⟨eval d, ?_, ?_, ?_⟩
  · rw [← hs]
    exact eval_above d
  · intro b
    rw [eval_end, hs, Category.id_comp]
  · rw [← eval_reindex, hd, eval_abstractPath]
end Vertical

namespace IndexedTree
variable {A W : Ordinary.{u}} {π : A ⟶ W} {M : Ordinary.{u}} {q : M ⟶ trees π}

theorem extend_line (R : Patching (Projection.ofMap q)) {F : Composition q} (hF : F.Lawful)
    {a : Bool → (trees π ⟶ M)} (ha : ∀ b, a b ≫ q = 𝟙 _)
    (L : Line A M) (h : L.Above q (Line.const (includeLeaf π)))
    (e : ∀ b, L.atEnd b = includeLeaf π ≫ a b) :
    ∃ K : Line (trees π) M, K.Above q (Line.const (𝟙 _)) ∧
      (∀ b, K.atEnd b = a b) ∧ K.reindex (includeLeaf π) = L := by
  refine Vertical.extend_line ?_ L h e
  intro t ht
  let R' := Vertical.patching R ha (Composition.homogeneous_lawful hF)
  have hF' := Vertical.compose_lawful ha hF
  exact ⟨extendLocal R' hF' t ht, rfl, extendLocal_section R' hF' t ht⟩

theorem extend_line_raised {N : Ordinary.{max u v}} {r : N ⟶ raise.{u,v}.obj (trees π)}
    (R : Patching (Projection.ofMap r)) {F : Composition r} (hF : F.Lawful)
    {a : Bool → (raise.{u,v}.obj (trees π) ⟶ N)} (ha : ∀ b, a b ≫ r = 𝟙 _)
    (L : Line (raise.obj A) N) (h : L.Above r (Line.const (raise.map (includeLeaf π))))
    (e : ∀ b, L.atEnd b = raise.map (includeLeaf π) ≫ a b) :
    ∃ K : Line (raise.obj (trees π)) N, K.Above r (Line.const (𝟙 _)) ∧
      (∀ b, K.atEnd b = a b) ∧ K.reindex (raise.map (includeLeaf π)) = L := by
  refine Vertical.extend_line ?_ L h e
  intro t ht
  let R' := Vertical.patching R ha (Composition.homogeneous_lawful hF)
  have hF' := Vertical.compose_lawful ha hF
  exact ⟨extendRaised R' hF' t ht, rfl, extendRaised_section R' hF' t ht⟩
end IndexedTree
end SquareKit.Cubical.SmoothModes
