import Price

namespace ScopedSharing

open FirstOrderCompiler SquareKit.Author Resources.FoldCompiler

def rank : {a : Ty} → Val Nat a → Nat
  | .base, n => n
  | .unit, _ => 0
  | .prod a b, p => max (rank (a := a) p.1) (rank (a := b) p.2)

theorem lookup_rank (v : Var Γ a) (ρ : Val Nat (context Γ)) :
    rank (a := a) (lookup v ρ) ≤ rank (a := context Γ) ρ := by
  induction v with
  | here => exact le_max_right _ _
  | there v ih => exact (ih ρ.1).trans (le_max_left _ _)

/-- This interpretation witnesses an unavoidable call on the left spine. -/
def tick (x _ : Nat) := x + 1

theorem rank_bound (t : Term (SquareKit.FiniteTheory.Op binarySig) Γ a)
    (ρ : Val Nat (context Γ)) :
    rank (a := a) (eval (binaryMeaning Nat tick) t ρ) ≤
      rank (a := context Γ) ρ + bodyCost (fun _ => 1) t := by
  induction t with
  | var v => exact lookup_rank v ρ
  | unit => exact Nat.zero_le _
  | fst t ih => exact (le_max_left _ _).trans (ih ρ)
  | snd t ih => exact (le_max_right _ _).trans (ih ρ)
  | pair p b ih jh =>
    rw [bodyCost, ← Nat.add_assoc]
    exact max_le ((ih ρ).trans (Nat.le_add_right _ _))
      ((jh ρ).trans (by omega))
  | letE p b ih jh =>
    rw [bodyCost, ← Nat.add_assoc]
    exact (jh (ρ,eval (binaryMeaning Nat tick) p ρ)).trans
      (Nat.add_le_add_right (max_le (Nat.le_add_right _ _) (ih ρ)) _)
  | prim p t ih =>
    cases p with
    | call name h =>
      have e : name = named 0 twoInputs := List.mem_singleton.mp h
      subst name
      rw [bodyCost, ← Nat.add_assoc]
      exact Nat.add_le_add_right ((le_max_left _ _).trans (ih ρ)) 1

open ScopedFamily IterationCost

theorem tick_count (s k d : Nat) (b : Nat → Nat) (h : ∀ x, b x = x + d) :
    (repeated k).eval tick s b = s + 1 + k * d := by
  induction k with
  | zero => rw [Nat.zero_mul, Nat.add_zero]; rfl
  | succ k ih => rw [repeated, Recipe.eval, h, ih, Nat.succ_mul, Nat.add_assoc]

def nested : ScopedFamily.Tree 0 :=
  .bind (.cat (.input false) (.input true))
    (.bind (.cat .here (.outer (.input false))) (.cat .here (.outer .here)))

theorem nested_tick (k : Nat) :
    (Plan.mk nested (repeated k)).value tick 0 0 = 2 + k * (2 + k) := by
  simp only [Plan.value, nested, ScopedFamily.Tree.read]
  rw [tick_count _ _ (2+k)]
  · rfl
  intro x
  change (repeated k).eval tick (x+1) (fun y => y+1) = _
  rw [tick_count _ _ 1 _ (fun _ => rfl), Nat.mul_one]
  omega

theorem required (k : Nat) (c : BinaryCode)
    (h : binaryValue Nat tick c 0 0 = (Plan.mk nested (repeated k)).value tick 0 0) :
    2 + k * (2 + k) ≤ bodyCost (fun _ => 1) c := by
  rw [← nested_tick, ← h]
  have e := rank_bound c ((),0,0)
  change binaryValue Nat tick c 0 0 ≤ 0 + _ at e
  rwa [Nat.zero_add] at e

theorem loop_price (p : Code n) (b : Code (n+1)) (k : Nat) :
    bodyCost (fun _ => 1) (loop p b k) =
      bodyCost (fun _ => 1) p + 1 + k * bodyCost (fun _ => 1) b :=
  (StackMachine.Traversal.calls_compile (binaryMeaning Nat tick) _ []).symm.trans
    (loop_calls tick p b k [])

theorem attained (k : Nat) :
    bodyCost (fun _ => 1) (emit false k nested) = 2 + k * (2+k) := by
  simp only [nested, emit, localCode, Bool.false_and, Bool.false_eq_true, ite_false, loop_price]
  change 2 + k * (2 + k * 1) = _
  rw [Nat.mul_one]

end ScopedSharing
