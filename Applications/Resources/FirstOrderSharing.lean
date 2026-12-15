import SquareKit.FirstOrderSubstitution
import Applications.Resources.FoldCompiler

/-! Sharing a repeated argument in the pure first-order source.

The caller identifies the repeated term. No equality on primitives is needed.
The right-hand side stays in its original context. Only the two reads
of the newest slot are in the extended context. The tariff counts primitive
calls during execution. It predicts neither physical sharing nor elapsed time.
Effectful or demand-sensitive evaluation needs a separate preservation law. -/
namespace FirstOrderCompiler.Term
variable {P : Ty → Ty → Type} {Γ Δ : Ctx} {a : Ty}

/-- Replace a pair of identical computations by two reads of one binding. -/
def sharePair (t : Term P Γ a) : Term P Γ (.prod a a) :=
  .letE t (.pair (.var .here) (.var .here))

theorem subst_sharePair (s : Sub P Γ Δ) (t : Term P Γ a) :
    subst s (sharePair t) = sharePair (subst s t) := rfl

theorem eval_sharePair {B : Type} (meaning : {i j : Ty} → P i j → Val B i → Val B j)
    (t : Term P Γ a) (ρ : Val B (context Γ)) :
    eval meaning (sharePair t) ρ = eval meaning (.pair t t) ρ := rfl

end FirstOrderCompiler.Term

namespace Resources.FoldCompiler
open FirstOrderCompiler
variable {P : Ty → Ty → Type} {Γ : Ctx} {a : Ty}
variable (charge : {i j : Ty} → P i j → Nat) (t : Term P Γ a)

/-- The scalar tariff assigns zero to binding, reads and pairing. -/
theorem bodyCost_sharePair : bodyCost charge t.sharePair = bodyCost charge t := rfl

theorem bodyCost_duplicate : bodyCost charge (.pair t t) = 2 * bodyCost charge t :=
  (Nat.two_mul _).symm

theorem sharePair_saving :
    bodyCost charge (.pair t t) = bodyCost charge t.sharePair + bodyCost charge t := by
  rw [bodyCost_sharePair, bodyCost_duplicate, Nat.two_mul]

theorem sharePair_cheaper_iff :
    bodyCost charge t.sharePair < bodyCost charge (.pair t t) ↔ 0 < bodyCost charge t := by
  rw [sharePair_saving, Nat.lt_add_right_iff_pos]

end Resources.FoldCompiler
