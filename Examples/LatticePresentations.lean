import SquareKit.Lawvere.LatticePresentation
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Tactic.DeriveFintype

/-! Checked order/equation/Lawvere clients, including a nondistributive lattice. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Examples.LatticePresentations
open CategoryTheory SquareKit.Lawvere
open LatticePresentation

example (S T : Set α) : (action (Set α)).act (presentation.symbol .join) ![S, T] = S ∪ T :=
  action_join _ _

/-- Transfer the order universal property through the six-equation interface. -/
theorem powerset_union_le (S T U : Set α) : S ∪ T ⊆ U ↔ S ⊆ U ∧ T ⊆ U := by
  have h := Algebra.join_le_iff (equationModel (Set α)) S T U
  change (S ⊔ T) ⊔ U = U ↔ S ⊔ U = U ∧ T ⊔ U = U at h
  simpa only [Set.sup_eq_union, Set.union_eq_right] using h

def preimageHom (f : α → β) : LatticeHom (Set β) (Set α) where
  toFun := Set.preimage f
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl

example (f : α → β) (g : β → γ) :
    homEquiv (Set γ) (Set α) ((preimageHom f).comp (preimageHom g)) =
      homEquiv (Set γ) (Set β) (preimageHom g) ≫
        homEquiv (Set β) (Set α) (preimageHom f) := homEquiv_comp _ _

/-- The five-element diamond M₃. The three atoms are incomparable. -/
inductive Diamond where
  | bottom | a | b | c | top
  deriving DecidableEq, Fintype

namespace Diamond
def join : Diamond → Diamond → Diamond
  | .bottom, right => right
  | left, .bottom => left
  | .top, _ => .top
  | _, .top => .top
  | left, right => if left = right then left else .top
def meet : Diamond → Diamond → Diamond
  | .top, right => right
  | left, .top => left
  | .bottom, _ => .bottom
  | _, .bottom => .bottom
  | left, right => if left = right then left else .bottom

instance : Max Diamond := ⟨join⟩
instance : Min Diamond := ⟨meet⟩
instance : Lattice Diamond := Lattice.mk'
  (by intro p q; cases p <;> cases q <;> decide)
  (by intro p q r; cases p <;> cases q <;> cases r <;> decide)
  (by intro p q; cases p <;> cases q <;> decide)
  (by intro p q r; cases p <;> cases q <;> cases r <;> decide)
  (by intro p q; cases p <;> cases q <;> decide)
  (by intro p q; cases p <;> cases q <;> decide)

theorem not_distributive : a ⊓ (b ⊔ c) ≠ (a ⊓ b) ⊔ (a ⊓ c) := by decide

abbrev equations : Algebra := equationModel Diamond
def categoricalModel : Model presentation.operations.theory (Type) :=
  modelEquivalence.functor.obj (Lat.of Diamond)

theorem recovered_join : equations.join a b = top := rfl
theorem recovered_meet : equations.meet a b = bottom := rfl
theorem recovered_order : @LE.le _ equations.lattice.toLE a b ↔ False := by
  change Diamond.join a b = b ↔ False
  decide

example : modelEquivalence.inverse.obj categoricalModel ≅ Lat.of Diamond :=
  (modelEquivalence.unitIso.app (Lat.of Diamond)).symm
end Diamond

/-- Nonemptiness is monotone but fails binary-meet preservation. -/
def nonemptyMap : Set Bool →o Prop where
  toFun := Set.Nonempty
  monotone' _ _ h := fun ⟨x, hx⟩ => ⟨x, h hx⟩

theorem nonempty_not_latticeHom :
    ¬ ∃ f : LatticeHom (Set Bool) Prop, ∀ S, f S = nonemptyMap S := by
  rintro ⟨f, hf⟩
  have h := f.map_inf' ({false} : Set Bool) {true}
  have disjoint : ({false} ∩ {true} : Set Bool) = ∅ := by
    ext b
    cases b <;> simp
  change f ({false} ∩ {true}) = (f {false} ∧ f {true}) at h
  rw [disjoint, hf, hf, hf] at h
  simp [nonemptyMap] at h

/-- The absence of constants permits an empty lattice carrier. -/
example : (equationModel PEmpty).Carrier = PEmpty := rfl

end Examples.LatticePresentations
