import Applications.Memoization.StencilSweep
import Applications.Matroid.PivotSweep
import Examples.FiniteSharing

/-! # A saved boundary, a bad order and a write-sensitive choice -/
set_option autoImplicit false
set_option warningAsError true
namespace Examples.OwnedSweep
open Applications.Memoization Applications.Matroid PivotScan

def circle (i : Fin 4) := i + 1
def back (i : Fin 4) := i - 1
def input : Vector Nat 4 := #v[1,2,4,8]

example : Stencil.choose false circle = .reuse (some 0) ∧
    Stencil.choose true circle = .fresh ∧ Stencil.choose false back = .fresh := by decide

/-- No single saved target suffices for this order under the read rule. -/
example : ¬ ∃ save : Option (Fin 4), ∀ i, i ≤ back i ∨ save = some (back i) := by
  intro h
  obtain ⟨save,he⟩ := (Stencil.reuse_iff false back).mpr ⟨rfl,h⟩
  rw [show Stencil.choose false back = .fresh by decide] at he
  contradiction

/-- The last row needs the original first entry. Backward traversal
dependencies can invalidate more than one such read. -/
example : Stencil.overwrite (· + ·) circle none input = #v[3,6,12,11] ∧
    Stencil.run (· + ·) circle false input = (#v[3,6,12,9],none) ∧
    Stencil.overwrite (· + ·) back (some 0) input ≠
      Vector.ofFn (Stencil.step (· + ·) back input.get) := by decide

example (x : Vector Nat 4) :
    Stencil.run (· + ·) back true x =
      (Vector.ofFn (Stencil.step (· + ·) back x.get),some x) :=
  Stencil.run_eq _ _ _ _

example (x : Fin 4 → Nat) (d : Nat) :
    (Stencil.iterate (· + ·) circle x d).get = Stencil.composed (· + ·) circle x d := by
  rw [Stencil.iterate_eq,Stencil.stored_eq]

example : Stencil.choose false (id : Fin 0 → Fin 0) = .reuse none := by decide

theorem binary {E : Type} {r : Nat} (v : E → Fin r → Fin 2) (xs : List E) :
    fusedTrace (· * ·) v xs = ColumnReduction.linearTrace (k := ZMod 2) v xs :=
  (fusedTrace_eq _ _ _).trans (FiniteSharing.binary_trace v _ xs)

open Tariff

/-- At the second pivot free writes favour reuse, but a write fee
of two favours the shorter frozen output schedule. -/
example :
    let hit := some (1 : Fin 12)
    fusedPrice 4 0 1 hit < withWrites 4 0 1 hit .frozen ∧
      withWrites 4 2 1 hit .frozen < fusedPrice 4 2 1 hit := by decide

example (i : Fin 12) :
    fusedPrice 4 0 2 (some i) ≤ price 4 2 (some i) .frozen ∧
      fusedPrice 4 2 2 (some i) + 24 = withWrites 4 2 2 (some i) .eager :=
  ⟨accepted _ _ _,eager_saving _ _ _ _⟩

end Examples.OwnedSweep
