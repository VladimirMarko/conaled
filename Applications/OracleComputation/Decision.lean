import Applications.OracleComputation.Observation
import Applications.Progress.Sequential
import SquareKit.Assembly

/-! An explicit ordinary program on all representatives of an assembly.
The Boolean convention is one for yes, zero for no. -/

namespace Realizability.Assembly.Decision
open Nat.Partrec (Code)
open OracleComputation (observe observe_sound observe_complete)
open Progress

variable {A B C : Assembly} {P : A.Carrier → Prop} {c : Code}

def Stops (A : Assembly) (c : Code) : Prop :=
  ∀ x n, A.Realizes n x → (c.eval n).Dom

def Accurate (A : Assembly) (P : A.Carrier → Prop) (c : Code) : Prop :=
  ∀ x n, A.Realizes n x → ∀ b ∈ c.eval n, (b = 1 ∧ P x) ∨ (b = 0 ∧ ¬ P x)

abbrev Decides (A : Assembly) (P : A.Carrier → Prop) (c : Code) :=
  Stops A c ∧ Accurate A P c

theorem Stops.pull {f : B.Carrier → A.Carrier} {u : Code}
    (h : Stops A c) (hu : Tracks B A u.eval f) : Stops B (.comp c u) := by
  intro y n hn
  obtain ⟨m, hm, hv⟩ := hu y n hn
  obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp (h _ _ hv)
  exact (Part.mem_bind_iff.mpr ⟨m, hm, hb⟩ : b ∈ (u.eval n).bind c.eval).1

theorem Accurate.pull {f : B.Carrier → A.Carrier} {u : Code}
    (h : Accurate A P c) (hu : Tracks B A u.eval f) :
    Accurate B (P ∘ f) (.comp c u) := by
  intro y n hn b hb
  obtain ⟨m, hm, hv⟩ := hu y n hn
  change b ∈ (u.eval n).bind c.eval at hb
  obtain ⟨r, hr, he⟩ := Part.mem_bind_iff.mp hb
  rw [Part.mem_unique hr hm] at he
  exact h _ _ hv _ he

theorem twice {f : B.Carrier → A.Carrier} {g : C.Carrier → B.Carrier} {u v : Code}
    (h : Decides A P c) (hu : Tracks B A u.eval f) (hv : Tracks C B v.eval g) :
    Decides C (P ∘ f ∘ g) (.comp (.comp c u) v) :=
  ⟨(h.1.pull hu).pull hv, (h.2.pull hu).pull hv⟩

/-- Reflection needs an effective way back, sufficient up to predicate agreement. -/
theorem reflect {f : B.Carrier → A.Carrier} {g : A.Carrier → B.Carrier} {v : Code}
    (h : Decides B (P ∘ f) c) (hv : Tracks A B v.eval g)
    (back : ∀ x, P (f (g x)) ↔ P x) : Decides A P (.comp c v) := by
  refine ⟨h.1.pull hv, fun x n hn b hb => ?_⟩
  simpa only [Function.comp_apply, back] using h.2.pull hv x n hn b hb

/-- The selected code sees the original input. Only its evaluation is demanded. -/
def branch (c yes no : Code) (n : Nat) : Part Nat :=
  (c.eval n).bind fun b => (if b = 1 then yes else no).eval n

theorem effective (c yes no : Code) : Nat.Partrec (branch c yes no) := by
  have hc : Partrec c.eval := Partrec.nat_iff.mpr (Code.exists_code.mpr ⟨c, rfl⟩)
  apply Partrec.nat_iff.mp
  apply hc.bind
  have flag : Computable fun x : Nat × Nat => decide (x.2 = 1) :=
    Primrec.eq.decide.to_comp.comp Computable.snd (Computable.const 1)
  exact (Code.eval_part.comp (flag.cond (Computable.const yes) (Computable.const no))
    Computable.fst).of_eq fun x => by by_cases h : x.2 = 1 <;> simp [h]

theorem select (h : Decides A P c) (yes no : Code) {x n} (hn : A.Realizes n x)
    [Decidable (P x)] :
    branch c yes no n = (if P x then yes else no).eval n := by
  obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp (h.1 x n hn)
  unfold branch
  rw [Part.eq_some_iff.mpr hb, Part.bind_some]
  rcases h.2 x n hn b hb with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ <;> simp [hp]

/-- One transition tries one bounded evaluator, not one instruction of the code. -/
def probe (c : Code) (n : Nat) : Machine Nat Nat := fun k =>
  match observe k c n with
  | none => .inr (k+1)
  | some b => .inl b

theorem probe_iff (c : Code) (n b : Nat) :
    (∃ k, Evaluates (probe c n) 0 b k) ↔ b ∈ c.eval n := by
  constructor
  · rintro ⟨k, h⟩
    generalize (0 : Nat) = start at h
    induction h with
    | done e =>
      unfold probe at e
      split at e <;> simp_all only [Sum.inl.injEq, reduceCtorEq]
      exact observe_sound (by assumption)
    | next _ _ ih => exact ih
  · intro hb
    obtain ⟨k, hk⟩ := (observe_complete c n b).mp hb
    suffices ∀ i j, i + j = k → ∃ t, Evaluates (probe c n) i b t from this 0 k (by simp)
    intro i j
    induction j generalizing i with
    | zero =>
      intro e
      exact ⟨1, .done (by simp [probe, show i = k by omega, hk])⟩
    | succ j ih =>
      intro e
      cases hi : observe i c n with
      | none =>
        obtain ⟨t, ht⟩ := ih (i+1) (by omega)
        exact ⟨_, .next (by simp [probe, hi]) ht⟩
      | some a =>
        have eq := Part.mem_unique (observe_sound hi) hb
        exact ⟨1, .done (by simp [probe, hi, eq])⟩

theorem certificate (c : Code) (n b : Nat) :
    (∃ fuel cost, check (probe c n) 0 (fuel, b, cost) = true) ↔ b ∈ c.eval n := by
  rw [← probe_iff]
  constructor
  · rintro ⟨fuel, cost, h⟩
    exact ⟨cost, check_sound h⟩
  · rintro ⟨k, h⟩
    exact ⟨k, k, by simp [check, search_complete h (le_refl k)]⟩

/-- Run the test, then probe just the selected branch from bound zero. -/
def dispatch (c yes no : Code) (n : Nat) :=
  sequential (probe c n) (family fun b => probe (if b = 1 then yes else no) n)
    (fun b => (b, 0))

theorem dispatch_iff (c yes no : Code) (n v : Nat) :
    (∃ k, Evaluates (dispatch c yes no n) (.inl 0) v k) ↔ v ∈ branch c yes no n := by
  rw [branch, Part.mem_bind_iff]
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨b, i, j, ht, ha, _⟩ := sequential_left_inv h
    exact ⟨b, (probe_iff _ _ _).mp ⟨i, ht⟩,
      (probe_iff _ _ _).mp ⟨j, family_evaluates_inv (f := fun a => probe (if a = 1 then yes else no) n) ha⟩⟩
  · rintro ⟨b, hb, hv⟩
    obtain ⟨i, hi⟩ := (probe_iff _ _ _).mpr hb
    obtain ⟨j, hj⟩ := (probe_iff _ _ _).mpr hv
    exact ⟨i + j, sequential_evaluates hi (family_evaluates hj)⟩

end Realizability.Assembly.Decision
