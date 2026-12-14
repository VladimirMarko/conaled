import RichReversal
import Bridge

/-! Recover the original formulas, monitor answers and strict endpoint tests. -/
namespace ReverseMath.Monitor.Rich.Original
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open Temporal.Monitor Temporal.Monitor.Compactness
open Model (full)
open Expansion

abbrev Form := Temporal.Monitor.Formula Bool

def bit : Bool → ℕ
  | false => 0
  | true => 1

noncomputable def code : Form → ℕ
  | .atom f => ⟪1,⟪bit (f false),bit (f true)⟫⟫
  | .not p => ⟪2,code p⟫
  | .next p => ⟪3,code p⟫
  | .and p q => ⟪4,⟪code p,code q⟫⟫
  | .untilWithin n p q => ⟪5,⟪n,⟪code p,code q⟫⟫⟫

variable {H : Horizon full} {E : Evaluation full} (W : Width H) (D : Direct E)

theorem horizon (p : Form) : W.h (code p) = p.horizon := by
  induction p <;> rw [W.eq] <;>
    simp_all [code,Layer.atCode,measure,Temporal.Monitor.Formula.horizon,Nat.add_comm 1]

  all_goals
    rw [Bridge.arithmetic_max (𝔐 := full)]
    split
    · exact (Nat.max_eq_right (Nat.le_of_lt ‹_›)).symm
    · exact (Nat.max_eq_left (Nat.le_of_not_lt ‹_›)).symm

/-- Compare the arithmetic order instance with the host order via strict order. -/
theorem arithmetic_le {𝔐 : Model} [RCA₀ 𝔐] (m n : 𝔐.N) :
    m ≤ n ↔ m < n + 1 := lt_succ_iff_le.symm

theorem sat {s : ℕ} {x : Trace} (ha : AgreesWith s {j | x j = true}) (p : Form)
    (k : ℕ) (hk : k + p.horizon < lh s) : Reads D.r (code p) s k ↔ p.Sat x k := by
  induction p generalizing k with
  | atom f =>
    simp only [Temporal.Monitor.Formula.horizon,Nat.add_zero] at hk
    rw [D.eq]
    simp [inspect,branch,code,E.atom s k hk,ha k hk,Temporal.Monitor.Formula.Sat]
    cases h : x k <;> cases h₁ : f false <;> cases h₂ : f true <;> simp [bit]
  | not _ ih =>
    rw [D.eq]
    simpa [inspect,branch,code,Temporal.Monitor.Formula.Sat] using not_congr (ih k hk)
  | next _ ih =>
    rw [D.eq]
    simpa [inspect,branch,code,Temporal.Monitor.Formula.Sat] using ih (k+1)
      (by simpa [Temporal.Monitor.Formula.horizon,Nat.add_assoc] using hk)
  | and _ _ l r =>
    rw [D.eq]
    simp only [Temporal.Monitor.Formula.horizon] at hk
    simpa [inspect,branch,code,Temporal.Monitor.Formula.Sat] using
      and_congr (l k (by omega)) (r k (by omega))
  | untilWithin n a b l r =>
    rw [D.eq]
    simp [inspect,branch,code,Temporal.Monitor.Formula.Sat]
    simp only [Temporal.Monitor.Formula.horizon] at hk
    simp only [arithmetic_le (𝔐 := full)]
    constructor
    · rintro ⟨d,hd,goal,pre⟩
      exact ⟨d,Nat.lt_succ_iff.mp hd,(r _ (by omega)).mp goal,fun j hj => (l _ (by omega)).mp (pre j hj)⟩
    · rintro ⟨d,hd,goal,pre⟩
      exact ⟨d,Nat.lt_succ_iff.mpr hd,(r _ (by omega)).mpr goal,fun j hj => (l _ (by omega)).mpr (pre j hj)⟩

/-- Use a fitting window for conclusive answers, even when the predicate is constant. -/
theorem verdicts {s : ℕ} {x : Trace} (ha : AgreesWith s {j | x j = true}) (p : Form) :
    let v := verdict p (run p (initial p) (observePrefix x (lh s)))
    (lh s ≤ W.h (code p) → v = .pending) ∧
    (W.h (code p) < lh s →
      (v = .satisfied ↔ Reads D.r (code p) s 0) ∧
      (v = .violated ↔ ¬ Reads D.r (code p) s 0)) := by
  rw [horizon W]
  have len : (observePrefix x (lh s)).length = lh s := List.length_ofFn
  constructor
  · intro h
    exact run_pending p _ (by omega)
  · intro h
    rw [sat D ha p 0 (by simpa using h)]
    exact run_complete p _ x (prefix_observed _ _) (by rw [len]; exact h)

theorem full_iff : Compact W D ↔ MonitorCompactness :=
  (compact_iff W D).trans ((Bridge.full_iff H E).trans
    (simpleCompactness_iff_paths.trans compactness_iff_paths.symm))

end ReverseMath.Monitor.Rich.Original

namespace ReverseMath.Monitor.Rich.Original
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open Temporal.Monitor Temporal.Monitor.Compactness
open Model (full)

def yes : Form := .atom (fun _ => true)
def no : Form := .atom (fun _ => false)
def pulse : Form := .atom id
def atEnd : Form := .and (.not pulse) (.next pulse)
def watch : Form := .untilWithin 2 pulse atEnd

def runOn (p : Form) (xs : List Bool) := verdict p (run p (initial p) xs)

example : runOn yes [] = .pending ∧ runOn yes [false] = .satisfied ∧
    runOn no [true] = .violated ∧ runOn (.untilWithin 0 no yes) [true] = .satisfied ∧
    runOn (.untilWithin 0 (.next no) yes) [true] = .pending := by decide +kernel

example : runOn watch [true,true,false] = .pending ∧
    runOn watch [true,true,false,true] = .satisfied ∧
    runOn watch [true,false,false,true] = .violated := by decide +kernel

variable {H : Horizon full} {E : Evaluation full} (W : Width H) (D : Direct E)

example : W.h (code (.untilWithin 0 (.next no) yes)) = 1 :=
  horizon W _

include W

theorem last_chance {s : ℕ} (h : lh s = 4)
    (ha : AgreesWith s {i | decide (i ≠ 2) = true}) :
    Reads D.r (code watch) s 0 := by
  have fit : W.h (code watch) < lh s := by rw [h,horizon W]; decide
  apply ((verdicts W D (x := fun i => decide (i ≠ 2)) ha watch).2 fit).1.mp
  rw [h]
  decide +kernel

theorem earlier_failure {s : ℕ} (h : lh s = 4)
    (ha : AgreesWith s {i | decide (i ≠ 1 ∧ i ≠ 2) = true}) :
    ¬ Reads D.r (code watch) s 0 := by
  have fit : W.h (code watch) < lh s := by rw [h,horizon W]; decide
  apply ((verdicts W D (x := fun i => decide (i ≠ 1 ∧ i ≠ 2)) ha watch).2 fit).2.mp
  rw [h]
  decide +kernel

end ReverseMath.Monitor.Rich.Original
