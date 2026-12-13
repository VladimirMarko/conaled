import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Set.Image
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Logic.Embedding.Basic

/-! Arrows of a labelled action followed by a free translation. -/

set_option autoImplicit false
set_option warningAsError true

namespace Orbifolds.Affine

variable {T X Y G : Type*}

/-- Translation, label and endpoint equation, in that order. -/
abbrev Transporter (translate : T → X → Y) (act : G → X → X) (x : X) (y : Y) :=
  {p : T × G // translate p.1 (act p.2 x) = y}

variable {translate : T → X → Y} {act : G → X → X} {x : X} {y : Y}

/-- Cancellation is needed only at the actual labelled images of the source. -/
def labelEmbedding (free : ∀ g, Function.Injective fun t => translate t (act g x)) :
    Transporter translate act x y ↪ G where
  toFun p := p.val.2
  inj' := by
    rintro ⟨⟨s, g⟩, hs⟩ ⟨⟨t, h⟩, ht⟩ (e : g = h)
    subst h
    exact Subtype.ext (Prod.ext (free g (hs.trans ht.symm)) rfl)

theorem mem_range_labelEmbedding
    (free : ∀ g, Function.Injective fun t => translate t (act g x)) (g : G) :
    g ∈ Set.range (labelEmbedding (y := y) free) ↔
      ∃ t, translate t (act g x) = y := by
  constructor
  · rintro ⟨⟨⟨t, h⟩, ht⟩, (e : h = g)⟩
    subst h
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨⟨(t, g), ht⟩, rfl⟩

section Integral

variable {ι R : Type*} [Ring R] [CharZero R]

/-- The lattice acts by addition in each coordinate. -/
def translateInt (z : ι → ℤ) (v : ι → R) : ι → R := fun i => z i + v i

theorem translateInt_injective (v : ι → R) :
    Function.Injective (fun z => translateInt z v) := by
  intro z w h
  funext i
  exact Int.cast_injective (α := R)
    (add_right_cancel (show (z i : R) + v i = (w i : R) + v i from congrFun h i))

variable (ρ : G → (ι → R) → (ι → R)) (u v : ι → R)

/-- Applies to every linear representation, including nonfaithful ones.
Only the value of each labelled map at the source enters the proof. -/
def integralLabel : Transporter translateInt ρ u v ↪ G :=
  labelEmbedding fun g => translateInt_injective (ρ g u)

theorem mem_range_integralLabel (g : G) :
    g ∈ Set.range (integralLabel ρ u v) ↔
      v - ρ g u ∈ Set.range (fun z : ι → ℤ => fun i => (z i : R)) := by
  rw [integralLabel, mem_range_labelEmbedding]
  exact exists_congr fun z => (eq_sub_iff_add_eq).symm

/-- Use this action locally to avoid overlapping the usual action when R = ℤ. -/
local instance latticeAction : AddAction (ι → ℤ) (ι → R) where
  vadd := translateInt
  zero_vadd x := by
    change translateInt 0 x = x
    ext
    simp [translateInt]
  add_vadd z w x := by
    change translateInt (z + w) x = translateInt z (translateInt w x)
    ext
    simp [translateInt, add_assoc]


theorem mem_range_iff_orbit (g : G) :
    g ∈ Set.range (integralLabel ρ u v) ↔ v ∈ AddAction.orbit (ι → ℤ) (ρ g u) :=
  (mem_range_labelEmbedding (fun h => translateInt_injective (ρ h u)) g).trans
    AddAction.mem_orbit_iff.symm

theorem finite_transporter [Finite G] : Finite (Transporter translateInt ρ u v) :=
  Finite.of_injective _ (integralLabel ρ u v).injective

theorem finite_stabilizer [Finite G] : Finite (Transporter translateInt ρ u u) :=
  finite_transporter ρ u u

end Integral
end Orbifolds.Affine
