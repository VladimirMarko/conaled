import Examples.SmoothFixedCoherence
import SquareKit.Internal.Cubical.SmoothFixedAction

/-! Use the very branch supplied to the coherent decoder to send
the two recovery homotopies of an equivalence through Flat. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothFixedAction
open CategoryTheory Limits SquareKit.Cubical.SmoothModes SquareKit.Cubical.Presheaf
  IndexedTree Points StageFilling Vertical Mixed Flat Recenter Crisp Decoding
universe u
variable {K : Context.{u+1}} {A D : Ordinary.{u+1}} {p : A ⟶ δ K} {d : D ⟶ δ K}

def AtDecoder (Y : Crisp.Action d) : Prop :=
  ∃ Z : SmoothFixedCoherence.Comparison Y.Q Y.s Y.e Y.y Y.M,
    Y = ⟨_, _, _, _, _, Y.e, Y.y, _, _, _, Y.M, _, Y.Q, Y.s, Z.code, Z.point, Z.branch⟩

theorem action_at (Q : LocalOperations d) (s : SmallFibers.{u+1,u} d) :
    ∃ Y : Crisp.Action d, Y.Q = Q ∧ AtDecoder Y := by
  let h := IsPullback.of_hasPullback d (delta (d.app here))
  let q := pullback.snd d (delta (d.app here))
  have e : IsPullback (pullback.fst d (delta (d.app here))) q d (raw.map d ≫ Flat.eval (δ K)) := by
    erw [eval_constant, Category.comp_id]
    exact h
  obtain ⟨x, a, y, M⟩ := Triple.generic e (IsPullback.of_hasPullback q (delta (q.app here)))
  obtain ⟨Z⟩ := SmoothFixedCoherence.at_type Q s h y M
  exact ⟨⟨_, _, _, _, _, h, y, _, _, _, M, _, Q, s, Z.code, Z.point, Z.branch⟩, rfl, Z, rfl⟩

variable (P : LocalOperations p) (s : SmallFibers.{u+1,u} p)
    (Q : LocalOperations d) (t : SmallFibers.{u+1,u} d)

include s t in
theorem mapped_equivalence {z : δ K ⟶ EquivalenceSpace.total p d}
    (e : z ≫ EquivalenceSpace.display p d = 𝟙 _) :
    ∃ (X : Crisp.Action p) (Y : Crisp.Action d) (f : A ⟶ D) (v : VerticalInverse p d f)
      (V : VerticalInverse (Flat.display p) (Flat.display d) (mapped v.over))
      (w : δ K ⟶ EquivalenceSpace.total (Flat.display p) (Flat.display d)),
      X.Q = P ∧ Y.Q = Q ∧ AtDecoder X ∧ AtDecoder Y ∧
      EquivalenceSpace.Represents p d (𝟙 _) z p d f (𝟙 _) (𝟙 _) ∧
      EquivalenceSpace.Represents (Flat.display p) (Flat.display d) (𝟙 _) w
        (Flat.display p) (Flat.display d) (mapped v.over) (𝟙 _) (𝟙 _) ∧
      V.inv = mapped v.inv_over ∧ X.Acts (f := f ≫ v.inv) v.left V.left ∧
      Y.Acts (f := v.inv ≫ f) v.right V.right := by
  obtain ⟨X, l, a⟩ := action_at P s
  obtain ⟨Y, r, b⟩ := action_at Q t
  obtain ⟨f, v, V, w, k⟩ := X.preserve_internal Y e
  exact ⟨X, Y, f, v, V, w, l, r, a, b, k⟩

end Examples.SmoothFixedAction
