import SquareKit.Internal.Cubical.SmoothVerticalAlong

/-! Cartesian change of the entire display and both varying endpoints. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Vertical.Along
open CategoryTheory Limits IndexedTree
universe u
variable {M N W V D E : Ordinary.{u}} {p : M ⟶ W} {q : N ⟶ V}
    {x : D ⟶ W} {y : E ⟶ V} {a : Bool → (D ⟶ M)} {b : Bool → (E ⟶ N)}
    (d : Along p x a) (e : Along q y b)
    {m : M ⟶ N} {σ : W ⟶ V} {i : D ⟶ E} (h : IsPullback m p q σ)
    (k : ∀ j, a j ≫ m = i ≫ b j)

include h k in
theorem change :
    ∃ f : d.total ⟶ e.total, IsPullback f d.display e.display i ∧
      e.line f = (d.line (𝟙 _)).post m := by
  have l : x ≫ σ = i ≫ y := by
    rw [← d.over false, Category.assoc, ← h.w, ← Category.assoc, k, Category.assoc, e.over]
  obtain ⟨f, r, t⟩ := e.line_exists (d.display ≫ i) ((d.line (𝟙 _)).post m) (by
    intro X I z j
    exact (congrArg (fun u => atLabel u ((d.line (𝟙 _)).val z j)) h.w).trans
      ((congrArg (atLabel σ) (d.line_above (𝟙 _) z j)).trans (congrArg (fun u => atLabel u z)
        (show (𝟙 _ ≫ d.display ≫ x) ≫ σ = (d.display ≫ i) ≫ y by
          rw [Category.id_comp, Category.assoc, l, Category.assoc])))) (by
    intro j
    change (d.line (𝟙 _)).atEnd j ≫ m = _
    rw [line_end, Category.id_comp, Category.assoc, k, Category.assoc])
  have w {P : Ordinary.{u}} (z : P ⟶ d.total) :
      e.line (z ≫ f) = (d.line z).post m := by rw [line_pre, t]; rfl
  have lift (s : PullbackCone e.display i) : ∃ z : s.pt ⟶ d.total,
      z ≫ f = s.fst ∧ z ≫ d.display = s.snd := by
    obtain ⟨K, u, v⟩ := Line.pullback h (e.line s.fst) (Line.const (s.snd ≫ x)) (by
      have a' : (e.line s.fst).post q = Line.const (s.fst ≫ e.display ≫ y) := Line.ext (e.line_above _)
      rw [a', ← Category.assoc, s.condition, Category.assoc, ← l]
      rfl)
    obtain ⟨z, c, o⟩ := d.line_exists s.snd K (by
      intro X I z j
      exact congrArg (fun L => Line.val L z j) v) (by
      intro j
      apply h.hom_ext
      · have a' : K.atEnd j ≫ m = (e.line s.fst).atEnd j := congrArg (fun L => Line.atEnd L j) u
        rw [a', line_end, s.condition, Category.assoc, Category.assoc, k]
      · have a' : K.atEnd j ≫ p = s.snd ≫ x := congrArg (fun L => Line.atEnd L j) v
        rw [a', Category.assoc, d.over])
    exact ⟨z, e.line_ext (by rw [Category.assoc, r, ← Category.assoc, c, s.condition]) (by rw [w, o, u]), c⟩
  refine ⟨f, ⟨⟨r⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => (lift s).choose)
    (fun s => (lift s).choose_spec.1) (fun s => (lift s).choose_spec.2) ?_⟩⟩, t⟩
  intro s z hz hb
  have c := hb.trans (lift s).choose_spec.2.symm
  apply d.line_ext c
  apply Line.ext
  intro X I v j
  apply Types.ext_of_isPullback ((h.app X).app I)
  · exact congrArg (fun L => Line.val L v j) (show (d.line z).post m = (d.line (lift s).choose).post m by
      rw [← w, hz, ← w ((lift s).choose), (lift s).choose_spec.1])
  · exact (d.line_above z v j).trans ((congrArg (fun u => atLabel x (atLabel u v)) c).trans
      (d.line_above _ v j).symm)
end SquareKit.Cubical.SmoothModes.Vertical.Along
