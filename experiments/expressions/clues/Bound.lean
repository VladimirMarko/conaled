import Prefix
import Mathlib.Data.Nat.Periodic

namespace Cut
open FreeMagma Identities FactorModel

theorem periodic {n : Nat} (pos : 0 < n) {x y : Stream} (a : Function.Periodic x n)
    (b : Function.Periodic y n) (h : Initial n x y) : x = y := by
  funext i
  exact (a.map_mod_nat i).symm.trans ((h _ (Nat.mod_lt i pos)).trans (b.map_mod_nat i))

/-- No common period is needed when a different proof establishes
the comparison on observed prefixes. -/
theorem settle {n : Nat} {p q : Problem}
    (a : ∀ x ∈ word p, ∀ y ∈ word q, Initial n x y → x = y)
    (ok : search (word p) (word q) n = .unknown n) : Valid p q :=
  (criterion p q).mpr (spell_injective (complete_at (unknown_iff.mp ok).2 a))

/-- The caller supplies a common positive period for every stream in both words. -/
theorem positive {n : Nat} (pos : 0 < n) {p q : Problem}
    (a : ∀ x ∈ word p, Function.Periodic x n) (b : ∀ y ∈ word q, Function.Periodic y n)
    (ok : search (word p) (word q) n = .unknown n) : Valid p q :=
  settle (fun x hx y hy => periodic pos (a x hx) (b y hy)) ok

#print axioms positive
end Cut
