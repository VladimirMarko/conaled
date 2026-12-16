import Strategy
import Prices

/-! The call comparison assumes a variable, so copying the base syntax costs no calls. -/

namespace ScopedSharing.Fast
open FirstOrderCompiler SquareKit.Author StackMachine Resources.FoldCompiler

theorem rename_calls {P : Ty → Ty → Type} (t : Term P Γ a) (s : Term.Ren Γ Δ) :
    bodyCost (fun _ => 1) (Term.rename s t) = bodyCost (fun _ => 1) t := by
  induction t generalizing Δ <;> simp_all only [Term.rename, bodyCost]

theorem act_calls (k : Nat) (p : Code n) (v : Var (ctx n) .base) :
    bodyCost (fun _ => 1) (act (k+1) p (.var v)) =
      bodyCost (fun _ => 1) p + 1 + bill 1 1 k := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    cases k with
    | zero => rw [act, bill]; rfl
    | succ m =>
      rw [act, bill]
      erw [bodyCost, ih (m/2) (by omega)]
      unfold shift
      erw [rename_calls]
      have c : bodyCost (fun _ => 1) (joinCode (n := n) (.var v) (.var v)) = 1 := rfl
      rw [c]
      split
      · omega
      · simp only [joinCode, bodyCost]
        omega

theorem same_calls {A : Type} (f : A → A → A) (m : Nat) (s : Tail) :
    Traversal.calls ((compile (target _ (binaryMeaning A f))
      (loop outerSeed (byBits (m+1)) (m+1))).code s) =
    Traversal.calls ((compile (target _ (binaryMeaning A f)) (emitFast (m+1))).code s) := by
  rw [loop_calls, fast_calls, byBits]
  erw [act_calls]
  rfl

def sample (n : Nat) :=
  let f := RightPowers.Trial.cycle
  (n, steps f (emit false n nested) [], steps f (emitFast n) [],
    steps f (loop outerSeed (byBits n) n) [])

#eval [1, 2, 3, 4, 7, 8, 16, 31].map sample
end ScopedSharing.Fast
