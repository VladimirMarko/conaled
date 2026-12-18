import Applications.Matroid.SyndromeOptimal
import Mathlib.InformationTheory.Hamming

/-! # Nearest binary codewords -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.SyndromeDecoder
open FieldPlucker
variable {E : Type*} [Fintype E] {n r : ℕ} (p : E ≃ Fin n) (v : E → Fin r → Bit)

def disagreement (y : E → Bit) (e : E) (b : Bit) : ℤ := if b ≠ y e then 1 else 0

theorem disagreement_sum (x y : E → Bit) :
    ∑ e, disagreement y e (x e) = (hammingDist x y : ℤ) := by
  unfold disagreement hammingDist
  rw [← Finset.sum_filter]
  simp

theorem hamming_optimal (y : E → Bit) {es : List E} (hd : es.Nodup) (hc : ∀ e, e ∈ es) :
    let w := (decode p v (disagreement y) es).get ∘ p
    w ∈ dependencySpace v ∧ ∀ u ∈ dependencySpace v, hammingDist w y ≤ hammingDist u y := by
  simpa only [disagreement_sum,Int.ofNat_le] using decode_optimal p v (disagreement y) hd hc

end Applications.Matroid.SyndromeDecoder
