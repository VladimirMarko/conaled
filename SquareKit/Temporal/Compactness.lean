import SquareKit.Temporal.Monitor

/-! Simultaneous satisfaction of bounded monitors and binary tree paths. -/
namespace Temporal.Monitor.Compactness

abbrev Word := List Bool
abbrev Trace := Nat → Bool
abbrev Tests := Nat → Formula Bool

def width (F : Tests) : Nat → Nat
  | 0 => 0
  | m+1 => max (width F m) ((F m).horizon + 1)

theorem horizon_lt_width (F : Tests) {i m : Nat} (h : i < m) :
    (F i).horizon + 1 ≤ width F m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [width]
    by_cases r : i = m
    · subst i
      exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

/-- No extension or coherence assumption on the different witnesses. -/
def FiniteWindows (F : Tests) : Prop :=
  ∀ m, ∃ w : Word, w.length = width F m ∧
    ∀ i < m, verdict (F i) (run (F i) (initial (F i)) w) = .satisfied

def Common (F : Tests) : Prop := ∃ x : Trace, ∀ i, (F i).Sat x 0

def pad (w : Word) : Trace := fun i => w[i]?.getD false

theorem prefix_pad (w : Word) : Prefix w (pad w) := by
  intro i hi
  simp [pad, hi]

theorem prefix_take {x : Trace} {w : Word} (h : Prefix w x) (n : Nat) :
    Prefix (w.take n) x := by
  intro i hi
  rw [List.length_take] at hi
  rw [List.getElem?_take, ite_eq_left (lt_min_iff.mp hi).1]
  exact h _ (lt_min_iff.mp hi).2

theorem observed_eq {w : Word} {x : Trace} (h : Prefix w x) :
    observePrefix x w.length = w := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < w.length
  · exact (prefix_observed x _ j (by simpa [observePrefix] using hj)).trans (h j hj).symm
  · simp [observePrefix, hj]

theorem finiteWindows_iff {F : Tests} :
    FiniteWindows F ↔ ∀ m, ∃ x : Trace, ∀ i < m, (F i).Sat x 0 := by
  constructor
  · intro h m
    obtain ⟨w, hw, ok⟩ := h m
    refine ⟨pad w, fun i hi => ?_⟩
    exact (run_complete (F i) w _ (prefix_pad w) (hw.symm ▸ horizon_lt_width F hi)).1.mp (ok i hi)
  · intro h m
    obtain ⟨x, hx⟩ := h m
    refine ⟨observePrefix x (width F m), by simp [observePrefix], fun i hi => ?_⟩
    exact (run_complete (F i) _ _ (prefix_observed x _)
      (by simpa [observePrefix] using horizon_lt_width F hi)).1.mpr (hx i hi)

/-- Binary tree paths with membership supplied as a Boolean test. -/
def ClosedUnderPrefixes (T : Word → Bool) : Prop :=
  ∀ w, T w = true → ∀ n, T (w.take n) = true

def AllLevels (T : Word → Bool) : Prop := ∀ n, ∃ w : Word, w.length = n ∧ T w = true

def Path (T : Word → Bool) (x : Trace) : Prop := ∀ n, T (observePrefix x n) = true

def BinaryPaths : Prop :=
  ∀ T : Word → Bool, ClosedUnderPrefixes T → AllLevels T → ∃ x, Path T x

def MonitorCompactness : Prop := ∀ F, FiniteWindows F → Common F

/-- At length n check just the first n monitors whose windows fit. -/
def testingTree (F : Tests) (w : Word) : Bool :=
  decide (∀ i : Fin w.length, (F i).horizon + 1 ≤ w.length →
    verdict (F i) (run (F i) (initial (F i)) w) = .satisfied)

theorem testingTree_iff (F : Tests) {w : Word} {x : Trace} (hw : Prefix w x) :
    testingTree F w = true ↔
      ∀ i < w.length, (F i).horizon + 1 ≤ w.length → (F i).Sat x 0 := by
  rw [testingTree, decide_eq_true_iff]
  constructor
  · intro h i hi fits
    exact (run_complete _ _ _ hw fits).1.mp (h ⟨i, hi⟩ fits)
  · intro h i fits
    exact (run_complete _ _ _ hw fits).1.mpr (h i i.isLt fits)

theorem testingTree_closed (F : Tests) : ClosedUnderPrefixes (testingTree F) := by
  intro w hw n
  rw [testingTree_iff F (prefix_take (prefix_pad w) n)]
  rw [testingTree_iff F (prefix_pad w)] at hw
  intro i hi fits
  have le : (w.take n).length ≤ w.length := by simp
  exact hw i (hi.trans_le le) (fits.trans le)

theorem testingTree_levels {F : Tests} (h : FiniteWindows F) :
    AllLevels (testingTree F) := by
  intro n
  obtain ⟨x, hx⟩ := finiteWindows_iff.mp h n
  have len : (observePrefix x n).length = n := by simp [observePrefix]
  refine ⟨observePrefix x n, len, ?_⟩
  rw [testingTree_iff F (prefix_observed x n), len]
  exact fun i hi _ => hx i hi

theorem testingTree_path (F : Tests) (x : Trace) :
    Path (testingTree F) x ↔ ∀ i, (F i).Sat x 0 := by
  constructor
  · intro h i
    let n := max (i+1) ((F i).horizon+1)
    have len : (observePrefix x n).length = n := by simp [observePrefix]
    have step := (testingTree_iff F (prefix_observed x n)).mp (h n)
    rw [len] at step
    exact step i (Nat.lt_of_succ_le (Nat.le_max_left _ _)) (Nat.le_max_right _ _)
  · intro h n
    rw [testingTree_iff F (prefix_observed x n)]
    exact fun i _ _ => h i

theorem compactness_of_paths (paths : BinaryPaths) : MonitorCompactness := by
  intro F h
  obtain ⟨x, hx⟩ := paths _ (testingTree_closed F) (testingTree_levels h)
  exact ⟨x, (testingTree_path F x).mp hx⟩

/-- Restrict the reverse implication to one atom and three connectives. -/
inductive Simple : Formula Bool → Prop
  | bit : Simple (.atom id)
  | neg {p} : Simple p → Simple (.not p)
  | conj {p q} : Simple p → Simple q → Simple (.and p q)
  | next {p} : Simple p → Simple (.next p)

def SimpleCompactness : Prop :=
  ∀ F : Tests, (∀ i, Simple (F i)) → FiniteWindows F → Common F

def tautology : Formula Bool := .not (.and (.atom id) (.not (.atom id)))

theorem simple_tautology : Simple tautology := .neg (.conj .bit (.neg .bit))

theorem sat_tautology (x : Trace) (n : Nat) : tautology.Sat x n := by
  simp [tautology, Formula.Sat]

def literal : Bool → Formula Bool
  | true => .atom id
  | false => .not (.atom id)

def begins : Word → Formula Bool
  | [] => tautology
  | b :: w => .and (literal b) (.next (begins w))

theorem simple_begins (w : Word) : Simple (begins w) := by
  induction w with
  | nil => exact simple_tautology
  | cons b w ih =>
    refine .conj ?_ (.next ih)
    cases b
    · exact .neg .bit
    · exact .bit

theorem begins_horizon (w : Word) : (begins w).horizon = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [begins, literal, Formula.horizon, ih, Nat.add_comm]

theorem prefix_cons (b : Bool) (w : Word) (x : Trace) :
    Prefix (b :: w) x ↔ x 0 = b ∧ Prefix w (fun i => x (i+1)) := by
  constructor
  · intro h
    refine ⟨?_, fun i hi => ?_⟩
    · simpa using (h 0 (by simp)).symm
    · simpa using h (i+1) (by simpa using hi)
  · rintro ⟨hb, hw⟩ (_ | i) hi
    · simp [hb]
    · simpa using hw i (by simpa using hi)

theorem sat_begins (w : Word) (x : Trace) (n : Nat) :
    (begins w).Sat x n ↔ Prefix w (fun j => x (n+j)) := by
  induction w generalizing n with
  | nil => simp [begins, sat_tautology, Prefix]
  | cons b w ih =>
    rw [begins, Formula.Sat, Formula.Sat, ih, prefix_cons]
    have hb : (literal b).Sat x n ↔ x n = b := by
      cases b <;> simp [literal, Formula.Sat]
    simp only [hb, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

/-- Breadth first, with the first bit changing fastest. Zero is empty. -/
def word : Nat → Word
  | 0 => []
  | n+1 => (n % 2 == 1) :: word (n / 2)
termination_by n => n
decreasing_by omega

def code : Word → Nat
  | [] => 0
  | b :: w => 2 * code w + (if b then 1 else 0) + 1

theorem word_code (w : Word) : word (code w) = w := by
  induction w with
  | nil => rw [code, word]
  | cons b w ih =>
    rw [code, word]
    have half : (2 * code w + (if b then 1 else 0)) / 2 = code w := by split <;> omega
    rw [half, ih]
    congr 1
    cases b <;> simp

/-- One tree query per formula. Only the word at this index is needed. -/
def testsOf (T : Word → Bool) : Tests := fun i =>
  if T (word i) then tautology else .not (begins (word i))

theorem simple_testsOf (T : Word → Bool) (i : Nat) : Simple (testsOf T i) := by
  unfold testsOf
  split
  · exact simple_tautology
  · exact .neg (simple_begins _)

theorem prefix_eq_take {u w : Word} {x : Trace} (hu : Prefix u x) (hw : Prefix w x)
    (le : u.length ≤ w.length) : u = w.take u.length := by
  have h := observed_eq (prefix_take hw u.length)
  rw [List.length_take, Nat.min_eq_left le, observed_eq hu] at h
  exact h

theorem sat_begins_zero (w : Word) (x : Trace) :
    (begins w).Sat x 0 ↔ Prefix w x := by
  simpa using sat_begins w x 0

/-- A node deep enough for the first m tests yields their common finite
witness. No sequence of choices of nodes is needed. -/
theorem testsOf_finite {T : Word → Bool} (closed : ClosedUnderPrefixes T)
    (levels : AllLevels T) : FiniteWindows (testsOf T) := by
  apply finiteWindows_iff.mpr
  intro m
  obtain ⟨w, len, member⟩ := levels (width (testsOf T) m)
  refine ⟨pad w, fun i hi => ?_⟩
  have fits := horizon_lt_width (testsOf T) hi
  rw [← len] at fits
  unfold testsOf at fits ⊢
  split
  · exact sat_tautology _ _
  · rename_i missing
    rw [ite_eq_right missing, Formula.horizon, begins_horizon] at fits
    rw [Formula.Sat, sat_begins_zero]
    intro matchWord
    have le : (word i).length ≤ w.length := by omega
    apply missing
    rw [prefix_eq_take matchWord (prefix_pad w) le]
    exact closed w member _

theorem testsOf_path (T : Word → Bool) (x : Trace) :
    (∀ i, (testsOf T i).Sat x 0) ↔ Path T x := by
  constructor
  · intro h n
    have step := h (code (observePrefix x n))
    rw [testsOf, word_code] at step
    by_contra missing
    rw [ite_eq_right missing, Formula.Sat, sat_begins_zero] at step
    exact step (prefix_observed x n)
  · intro path i
    unfold testsOf
    split
    · exact sat_tautology _ _
    · rename_i missing
      rw [Formula.Sat, sat_begins_zero]
      intro hw
      apply missing
      have h := path (word i).length
      rwa [observed_eq hw] at h

theorem paths_of_simple (h : SimpleCompactness) : BinaryPaths := by
  intro T closed levels
  obtain ⟨x, hx⟩ := h _ (simple_testsOf T) (testsOf_finite closed levels)
  exact ⟨x, (testsOf_path T x).mp hx⟩

theorem compactness_iff_paths : MonitorCompactness ↔ BinaryPaths :=
  ⟨fun h => paths_of_simple (fun F _ => h F), compactness_of_paths⟩

theorem simpleCompactness_iff_paths : SimpleCompactness ↔ BinaryPaths :=
  ⟨paths_of_simple, fun h F _ => compactness_of_paths h F⟩

/-- Collect failure indices only over a finite set of candidates. -/
private theorem finite_failures {α : Type} [DecidableEq α]
    (fails : α → Nat → Prop) (h : ∀ a, ∃ i, fails a i) (s : Finset α) :
    ∃ m, ∀ a ∈ s, ∃ i < m, fails a i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨i, hi⟩ := h a
    obtain ⟨m, hm⟩ := ih
    refine ⟨max (i+1) m, ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ⟨i, by omega, hi⟩
    · obtain ⟨j, hj, hj'⟩ := hm b hb
      exact ⟨j, by omega, hj'⟩

/-- A common width cuts the argument down to finitely many words. -/
theorem common_of_uniform_width {F : Tests} (finite : FiniteWindows F)
    (B : Nat) (bound : ∀ i, (F i).horizon + 1 ≤ B) : Common F := by
  by_contra no
  have fail (w : Fin B → Bool) : ∃ i, ¬ (F i).Sat (pad (List.ofFn w)) 0 := by
    by_contra! h
    exact no ⟨_, h⟩
  obtain ⟨m, hm⟩ := finite_failures _ fail Finset.univ
  obtain ⟨x, hx⟩ := finiteWindows_iff.mp finite m
  obtain ⟨i, hi, bad⟩ := hm (fun j => x j) (Finset.mem_univ _)
  apply bad
  apply ((F i).sat_prefix x _ 0 ?_).mp (hx i hi)
  intro j hj
  have hjB : j < B := by have := bound i; omega
  simp [pad, hjB]

/-- Add unbounded eventuality to the finite list of requirements that
each successive bit be false. Every finite part works, the whole fails. -/
theorem eventuality_counterexample :
    (∀ m : Nat, ∃ x : Trace, (∃ j, x j = true) ∧ ∀ i < m, x i = false) ∧
    ¬ ∃ x : Trace, (∃ j, x j = true) ∧ ∀ i, x i = false := by
  constructor
  · intro m
    obtain ⟨x, y, agree, never, later⟩ := unbounded_undetermined m
    refine ⟨y, later, fun i hi => ?_⟩
    have hx := prefix_observed x m i (by simpa [observePrefix] using hi)
    rw [agree, prefix_observed y m i (by simpa [observePrefix] using hi)] at hx
    have he := Option.some.inj hx
    exact Bool.eq_false_iff.mpr (fun h => never ⟨i, he ▸ h⟩)
  · rintro ⟨x, ⟨j, hj⟩, all⟩
    simp [all] at hj

end Temporal.Monitor.Compactness
