import SquareKit.Temporal.Compactness
import Mathlib.Order.KonigLemma

namespace Examples.MonitorCompactness
open Temporal.Monitor Temporal.Monitor.Compactness

/-- Instantiate the abstract path premise using Mathlib's finite inverse
systems. This additional step is separate from both reductions. -/
abbrev Level (T : Word → Bool) (n : Nat) :=
  {w : Fin n → Bool // T (List.ofFn w) = true}

theorem take_level {i j : Nat} (h : i ≤ j) (w : Fin j → Bool) :
    (List.ofFn w).take i = List.ofFn (fun k => w (Fin.castLE h k)) := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < i
  · simp [hk, hk.trans_le h]
  · simp [hk]

def restrict {T : Word → Bool} (closed : ClosedUnderPrefixes T) {i j : Nat}
    (h : i ≤ j) (w : Level T j) : Level T i :=
  ⟨fun k => w.val (Fin.castLE h k), by
    rw [← take_level]
    exact closed _ w.property i⟩

theorem host_paths : BinaryPaths := by
  intro T closed levels
  have inhabited (i : Nat) : Nonempty (Level T i) := by
    obtain ⟨w, rfl, hw⟩ := levels i
    exact ⟨w.get, by rwa [List.ofFn_get]⟩
  obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite
    (α := Level T) (restrict closed)
    (by intros; rfl) (by intros; rfl) (fun _ _ => Set.toFinite _)
  let x : Trace := fun i => (f (i+1)).val ⟨i, by omega⟩
  refine ⟨x, fun n => ?_⟩
  have eq : observePrefix x n = List.ofFn (f n).val := by
    apply congrArg List.ofFn
    funext i
    have e := congrArg Subtype.val (hf (show i.val+1 ≤ n from i.isLt))
    exact (congrFun e ⟨i.val, Nat.lt_succ_self _⟩).symm
  rw [eq]
  exact (f n).property

theorem host_compactness : MonitorCompactness := compactness_of_paths host_paths

/-- Test i requires silence at i. No single finite window suffices
for every test. -/
def silence : Tests
  | 0 => .not (.atom id)
  | i+1 => .next (silence i)

theorem silence_horizon (i : Nat) : (silence i).horizon = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [silence, Formula.horizon, ih, Nat.add_comm]

theorem sat_silence (x : Trace) (n i : Nat) :
    (silence i).Sat x n ↔ x (n+i) = false := by
  induction i generalizing n with
  | zero => simp [silence, Formula.Sat]
  | succ i ih =>
    rw [silence, Formula.Sat, ih]
    simp [Nat.add_assoc, Nat.add_comm 1]

/-- The witnesses used here disagree at the first bit beyond the
shorter test sequence. -/
theorem finite_silence : FiniteWindows silence := by
  apply finiteWindows_iff.mpr
  intro m
  refine ⟨fun j => decide (m ≤ j), fun i hi => ?_⟩
  simp [sat_silence, hi]

example : Common silence := host_compactness _ finite_silence

example : Common (fun _ => silence 0) := by
  refine common_of_uniform_width ?_ 1 (fun _ => Nat.le_refl 1)
  apply finiteWindows_iff.mpr
  exact fun _ => ⟨fun _ => false, fun _ _ => by simp [sat_silence]⟩

example : testingTree silence [false, false] = true := by decide
example : testingTree silence [false, true] = false := by decide

/-- At length one the first test still needs another observation. -/
example : testingTree (fun _ => silence 1) [true] = true := by decide
example : testingTree (fun _ => silence 1) [true, true] = false := by decide

theorem forbidden_prefix (T : Word → Bool) (w : Word) (missing : T w = false)
    (x : Trace) (starts : Prefix w x) :
    ¬ (testsOf T (code w)).Sat x 0 := by
  rw [testsOf, word_code, missing]
  simpa [Formula.Sat, sat_begins_zero] using starts

/-- A single extra unbounded requirement destroys this instance. -/
theorem eventuality_breaks_compactness :
    (∀ m, ∃ x : Trace, (∃ j, x j = true) ∧ ∀ i < m, (silence i).Sat x 0) ∧
    ¬ ∃ x : Trace, (∃ j, x j = true) ∧ ∀ i, (silence i).Sat x 0 := by
  simpa only [sat_silence, Nat.zero_add] using eventuality_counterexample

end Examples.MonitorCompactness
