import SquareKit.Internal.Cubical.SmoothCrispSubstitution

/-! Evaluate the same rule on a small local family and a cartesian substitution. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothCrispExchange
open CategoryTheory SquareKit.Cubical SmoothModes IndexedTree Mixed Points Flat Flat.Pair
universe u
variable {L H : Presheaf.Context.{u+1}} {B C : Ordinary.{u+1}}
    {q : B ⟶ δ L} {r : C ⟶ δ H} {f : C ⟶ B} {τ : H ⟶ L}
    {b : Bool → (δ L ⟶ B)} {c : Bool → (δ H ⟶ C)}
    (R : Patching (Projection.ofMap q)) {F : Composition q} (hF : F.Lawful)
    (s : SmallFibers.{u+1, u} q) (hb : ∀ j, b j ≫ q = 𝟙 _)
    (l : IsPullback f r q (StageFilling.delta τ)) (hc : ∀ j, c j ≫ r = 𝟙 _)
    (d : ∀ j, c j ≫ f = StageFilling.delta τ ≫ b j)

theorem substitution :
    let h := local_large q s R hF
    ∃ (e : Exchange q b) (v : Exchange r c),
      localRule.inverse.Restricts e.inverse (left h hb) (right h hb) ∧
      localRule.inverse.Restricts v.inverse (left (l.paste_horiz h) hc) (right (l.paste_horiz h) hc) ∧
      e.inverse.Restricts v.inverse (onSource l d hc hb) (onTarget l d) := by
  intro h
  obtain ⟨e, u⟩ := local_instance q b hb R hF s
  obtain ⟨v, w⟩ := apply_rule (l.paste_horiz h) hc localRule
  exact ⟨e, v, u, w, substitute h hb l hc d u w⟩
end Examples.SmoothCrispExchange
