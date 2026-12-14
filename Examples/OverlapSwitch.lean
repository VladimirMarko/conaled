import Examples.OverlapEdit
import Examples.OverlapControls

/-! A single label may need different replacements at different endpoints. -/

namespace SquareKit.FiniteTheory.Comparison.Overlap

theorem reason_mem (b : Block) (x : Fin b.xs.length) (y : Fin b.ys.length) (l : String) :
    l ∈ reasons b x y ↔ b.Reason x y l := by
  simp [reasons, Block.Reason]

/-- One may choose an output label using both inputs exactly when
the two operations preserve the relation. -/
theorem can_explain (b : Block) (f : Fin b.xs.length → Fin b.xs.length)
    (g : Fin b.ys.length → Fin b.ys.length) :
    (∀ x y, b.groups.Shares x y → b.groups.Shares (f x) (g y)) ↔
    ∀ x y l, b.Reason x y l → ∃ k, b.Reason (f x) (g y) k := by
  constructor
  · exact fun h x y l r => h x y ⟨l,r⟩
  · rintro h x y ⟨l,r⟩
    exact h x y l r

open Shades

def switched : Block :=
  ⟨"blur","bit","tone",[["a","h"],["b","c"]],[["a","h"],["a","c"],["b"]]⟩

def flipBit (x : Value bit.n) := run bit.model negative 0 x
def flipTone (y : Value tone.n) := run tone.model negative 0 y

theorem switched_grid :
    switched.groups.grid = blur ∧
    Link.Laws ops (edge bit tone switched.groups.grid) bit.model tone.model :=
  by decide +kernel

theorem keeps_relation :
    ∀ (x : Value bit.n) (y : Value tone.n), switched.groups.Shares x y →
      switched.groups.Shares (flipBit x) (flipTone y) := by
  intro x y
  have p : ∀ (u : Value bit.n) (v : Value tone.n), edge bit tone switched.groups.grid u v →
      edge bit tone switched.groups.grid (flipBit u) (flipTone v) := by
    intro u v
    unfold flipBit flipTone
    rw [run_eq, run_eq]
    revert u v
    decide +kernel
  exact fun h => (Groups.edge_iff bit tone switched.groups _ _).mp
    (p x y ((Groups.edge_iff bit tone switched.groups x y).mpr h))

example : ∀ x y l, switched.Reason x y l →
    ∃ k, switched.Reason (flipBit x) (flipTone y) k :=
  (can_explain switched flipBit flipTone).mp keeps_relation

theorem no_label_map :
    ¬ ∃ k : String → String, ∀ (x : Value bit.n) (y : Value tone.n) l, switched.Reason x y l →
      switched.Reason (flipBit x) (flipTone y) (k l) := by
  rintro ⟨k,h⟩
  have left := h 0 0 "a" (by unfold Block.Reason; decide +kernel)
  have right := h 0 1 "a" (by unfold Block.Reason; decide +kernel)
  have left := (reason_mem switched _ _ _).mpr left
  have right := (reason_mem switched _ _ _).mpr right
  change k "a" ∈ ["b"] at left
  change k "a" ∈ ["c"] at right
  simp at left right
  exact (by decide : "b" ≠ "c") (left.symm.trans right)

end SquareKit.FiniteTheory.Comparison.Overlap
