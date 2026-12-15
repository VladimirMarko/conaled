import Feedback

/-! Link guarded equations to a producer and all its future observations. -/

set_option autoImplicit false
set_option warningAsError true

namespace Feedback
open SquareKit.GuardedStreams SquareKit.GuardedStreamCompiler
open SquareKit.GuardedStreamCompiler.Execution

variable {A : Type}

abbrev Operations (A : Type) := Execution A Empty (Stream A) (A → A) (A → A → A) A

def operations (A : Type) : Operations A where
  constant := id
  parameter := Empty.elim
  reference := id
  operation f _ x := f x
  binary := id

theorem realizes (A : Type) : (operations A).Realizes (semantics A) :=
  ⟨rfl, rfl, rfl, fun _ _ _ => rfl, rfl⟩

theorem compiled (E : Operations A) (R : E.Realizes (semantics A)) (t : Code A) :
    compile E.target t = denote (semantics A) t :=
  (E.compiled_eval t).trans (funext (E.eval_realizes _ R t))

def emit (t : Code A) (seed : A) (n : Nat) : List A :=
  Progress.unfold ((operations A).step t seed) [] n

theorem emit_correct (t : Code A) (g : guarded t = true) (seed : A)
    (s : Stream A) (eq : result t g seed = s) (n : Nat) :
    emit t seed n = (List.range n).map s := by
  subst s
  unfold emit
  simpa only [List.length_nil, Nat.zero_add] using
    (operations A).emitted_correct _ (realizes A) t g seed _ (solves t g seed) n []
      (by intro i h; exact False.elim (Nat.not_lt_zero i h))

theorem resume (E : Operations A) (R : E.Realizes (semantics A))
    (t : Code A) (g : guarded t = true) (seed : A) (s : Stream A)
    (fixed : s = denote (semantics A) t s) (xs : List A) (valid : Agrees xs s) (n : Nat) :
    let step := E.step t seed
    let ys := Progress.advance step xs n
    Progress.Delivers (Progress.guarded step) xs
      ((List.range n).map fun i => s (xs.length + i)) ys n ∧
    Agrees ys s ∧ ys.length = xs.length + n := by
  refine ⟨?_, ?_⟩
  · rw [← E.emitted_correct _ R t g seed s fixed n xs valid]
    exact E.delivery _ _ _ _
  · induction n generalizing xs with
    | zero => exact ⟨valid, rfl⟩
    | succ n ih =>
      obtain ⟨ok, len⟩ := ih _ (E.step_agrees _ R t g seed s fixed xs valid)
      refine ⟨ok, len.trans ?_⟩
      simp only [Execution.step, List.length_append, List.length_singleton]
      omega

end Feedback

namespace Feedback
open SquareKit.GuardedStreams SquareKit.GuardedStreamCompiler

variable {A : Type}

theorem retained (E : Operations A) (t : Code A) (seed : A) (xs : List A) (n : Nat) :
    Progress.advance (E.step t seed) xs n = xs ++ Progress.unfold (E.step t seed) xs n := by
  induction n generalizing xs with
  | zero => simp [Progress.advance, Progress.unfold]
  | succ n ih =>
    rw [Progress.advance, Progress.unfold, ih]
    simp [Execution.step]

def request (t : Code A) (seed : A) (n : Nat) (xs : List A) : List A × List A :=
  let ys := Progress.advance ((operations A).step t seed) xs (n - xs.length)
  (ys.take n, ys)

theorem request_exact (t : Code A) (g : guarded t = true) (seed : A)
    (s : Stream A) (eq : result t g seed = s) (n m : Nat) :
    request t seed n ((List.range m).map s) =
      ((List.range n).map s, (List.range (max m n)).map s) := by
  have all (k : Nat) : Progress.advance ((operations A).step t seed) [] k =
      (List.range k).map s := by
    rw [retained, List.nil_append]
    exact emit_correct t g seed s eq k
  unfold request
  dsimp only
  rw [List.length_map, List.length_range, ← all m, ← Progress.advance_add,
      show m + (n - m) = max m n by omega, all, ← List.map_take, List.take_range]
  rw [min_eq_left (Nat.le_max_right _ _)]

end Feedback
