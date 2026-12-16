import Applications.Matroid.Krasner
import Examples.MatroidThreeTerm

/-! # Exchange across a detour and restriction to one Krasner component -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidLocalExchange
open Applications.Matroid Applications.Matroid.Coefficients MatroidThreeTerm Set

/-- The first replacement introduces 6, which does not survive. Local
exchange forces a direct first move removing 2 toward the disjoint target. -/
theorem detour (P : Set ℕ → Prop) (h : LocalExchange P)
    (h₀ : P {0,1,2}) (h₁ : P {6,1,2}) (h₂ : P {3,6,2})
    (h₃ : P {4,3,2}) (h₄ : P {5,4,3}) :
    ∃ y ∈ ({5,4,3} : Set ℕ), P {y,0,1} := by
  have step {A B : Set ℕ} (path : BasisPath P {0,1,2} A) (x y : ℕ)
      (hx : x ∈ A) (hy : y ∉ A) (hb : P B) (he : insert y (A \ {x}) = B) :
      BasisPath P {0,1,2} B := by
    subst B
    exact path.step x y hx hy hb
  have p₁ := step (.refl h₀) 0 6 (by simp) (by simp) h₁ (by ext; simp)
  have p₂ := step p₁ 1 3 (by simp) (by simp) h₂ (by ext; simp; omega)
  have p₃ := step p₂ 6 4 (by simp) (by simp) h₃ (by ext; simp; omega)
  have p₄ := step p₃ 2 5 (by simp) (by simp) h₄ (by ext; simp; omega)
  obtain ⟨y,hy,hn⟩ := h.exchange p₄ 2 (by simp)
  have he : ({0,1,2} : Set ℕ) \ {2} = {0,1} := by ext; simp; omega
  rw [he] at hn
  exact ⟨y,hy.1,hn⟩

def triples := twoBlocks.map (Krasner.support (ZMod 2))

theorem three : triples.ThreeTerm := threeTerm.map _

theorem not_weak : ¬ triples.Weak := by
  intro h
  apply no_exchange
  simpa only [_root_.Matroid.ExchangeProperty,triples,PluckerCoordinates.map_isBase] using h.1

theorem supported_block (a : Bool) : triples.IsBase (range (block a)) := by
  simpa only [triples, PluckerCoordinates.map_isBase] using
    (twoBlocks.isBase_range _).mpr (supported a)

theorem restricted_weak (a : Bool) :
    (PluckerCoordinates.component (supported_block a)).Weak :=
  three.component_weak _

theorem restricted_bases (a : Bool) (D : Set Label) :
    (PluckerCoordinates.component (supported_block a)).IsBase D ↔ D = range (block a) := by
  rw [PluckerCoordinates.component_isBase_iff]
  constructor
  · intro path
    exact isolated a (path.mono fun B hb ↦ by simpa only [triples,
      PluckerCoordinates.map_isBase] using hb)
  rintro rfl
  exact .refl (supported_block a)

end Examples.MatroidLocalExchange
