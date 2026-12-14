import Reversal
import ReverseMath.OmegaModel.Basic
import SquareKit.Temporal.Compactness

/-! Compare the full model on the natural numbers with the original monitor semantics. -/
namespace ReverseMath.Monitor.Bridge
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open Temporal.Monitor Temporal.Monitor.Compactness
open Model (full)

inductive Represents : ℕ → Temporal.Monitor.Formula Bool → Prop
  | atom : Represents 0 (.atom id)
  | not {i p} : Represents i p → Represents (neg i) (.not p)
  | next {i p} : Represents i p → Represents (step i) (.next p)
  | and {i j p q} : Represents i p → Represents j q → Represents (both i j) (.and p q)

theorem encode {p} (hp : Simple p) : ∃ i, Represents i p := by
  induction hp with
  | bit => exact ⟨_, .atom⟩
  | neg _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .not h⟩
  | next _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .next h⟩
  | conj _ _ l r =>
    obtain ⟨_, hl⟩ := l
    obtain ⟨_, hr⟩ := r
    exact ⟨_, .and hl hr⟩

theorem decode (i : ℕ) : ∃ p, Simple p ∧ Represents i p := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases cases_code i with rfl | ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, v, rfl⟩
    · exact ⟨_, .bit, .atom⟩
    · obtain ⟨_, hp, h⟩ := ih u (neg_lt u)
      exact ⟨_, .neg hp, .not h⟩
    · obtain ⟨_, hp, h⟩ := ih u (step_lt u)
      exact ⟨_, .next hp, .next h⟩
    · obtain ⟨_, hp, h⟩ := ih u (left_lt u v)
      obtain ⟨_, hq, e⟩ := ih v (right_lt u v)
      exact ⟨_, .conj hp hq, .and h e⟩

variable (H : Horizon full) (E : Evaluation full)

/-- Use the order characterization to compare the model and host maximum operations. -/
theorem arithmetic_max {𝔐 : Model} [RCA₀ 𝔐] (m n : 𝔐.N) :
    max m n = if m < n then n else m := by
  split
  · exact max_eq_right (LT.lt.le ‹_›)
  · exact max_eq_left (not_lt.mp ‹_›)

theorem horizon {i p} (hp : Represents i p) : H.h i = p.horizon := by
  induction hp <;>
    simp_all [Temporal.Monitor.Formula.horizon, H.atom, H.not, H.next, H.and, Nat.add_comm 1]
  rw [arithmetic_max (𝔐 := full)]
  split
  · exact (Nat.max_eq_right (Nat.le_of_lt ‹_›)).symm
  · exact (Nat.max_eq_left (Nat.le_of_not_lt ‹_›)).symm

theorem sat {s : ℕ} {x : Trace} (ha : AgreesWith s {k | x k = true}) {i p} (hp : Represents i p)
    (k : ℕ) (hk : k + p.horizon < lh s) : Reads E.r i s k ↔ p.Sat x k := by
  induction hp generalizing k with
  | atom =>
    simp only [Temporal.Monitor.Formula.horizon, Nat.add_zero] at hk
    rw [E.atom s k hk]
    exact ha k hk
  | not _ ih =>
    rw [E.not]
    exact not_congr (ih k hk)
  | next _ ih =>
    rw [E.next]
    exact ih (k + 1) (by simpa [Temporal.Monitor.Formula.horizon, Nat.add_assoc] using hk)
  | and _ _ l r =>
    rw [E.and]
    simp only [Temporal.Monitor.Formula.horizon] at hk
    exact and_congr (l k ((Nat.add_le_add_left (Nat.le_max_left _ _) k).trans_lt hk))
      (r k ((Nat.add_le_add_left (Nat.le_max_right _ _) k).trans_lt hk))

theorem segment (x : Trace) (n : ℕ) :
    ∃ s : ℕ, IsBinarySeq s ∧ lh s = n ∧ AgreesWith s {i | x i = true} :=
  window (𝔐 := full) (X := {i | x i = true}) (Set.mem_univ _) n

variable {F : Tests} {f : ℕ → ℕ}

theorem finite_iff (h : ∀ i, Represents (f i) (F i)) :
    Windows H E f ↔ FiniteWindows F := by
  rw [finiteWindows_iff]
  constructor
  · intro hw m
    obtain ⟨s, _, hp⟩ := hw m
    let x : Trace := fun i ↦ decide (znth s i = 1)
    have ha : AgreesWith s {i | x i = true} := fun i _ ↦ by simp [x]
    refine ⟨x, fun i hi ↦ ?_⟩
    obtain ⟨fit, ok⟩ := hp i hi
    rw [horizon H (h i)] at fit
    exact (sat E ha (h i) 0 (by simpa using fit)).mp ok
  · intro hw m
    obtain ⟨x, hx⟩ := hw m
    obtain ⟨s, hs, hl, ha⟩ := segment x (width F m)
    refine ⟨s, hs, fun i hi ↦ ?_⟩
    have fit : (F i).horizon < lh s := hl.symm ▸ horizon_lt_width F hi
    exact ⟨by rw [horizon H (h i)]; exact fit,
      (sat E ha (h i) 0 (by simpa using fit)).mpr (hx i hi)⟩

theorem trace_iff (h : ∀ i, Represents (f i) (F i)) (x : Trace) :
    Common H E f {i | x i = true} ↔ ∀ i, (F i).Sat x 0 := by
  constructor
  · intro hc i
    obtain ⟨_, _, ha, fit, ok⟩ := hc i
    rw [horizon H (h i)] at fit
    exact (sat E ha (h i) 0 (by simpa using fit)).mp ok
  · intro hx i
    obtain ⟨s, hs, hl, ha⟩ := segment x ((F i).horizon + 1)
    have fit : (F i).horizon < lh s := hl.symm ▸ Nat.lt_succ_self _
    exact ⟨s, hs, ha, by rw [horizon H (h i)]; exact fit,
      (sat E ha (h i) 0 (by simpa using fit)).mpr (hx i)⟩

/-- This comparison uses external choice to code a whole host sequence. -/
theorem full_iff : SimpleCompact H E ↔ SimpleCompactness := by
  classical
  constructor
  · intro hc tests hs hw
    choose f hf using fun i ↦ encode (hs i)
    obtain ⟨X, _, hx⟩ := hc f (Set.mem_univ _) ((finite_iff H E hf).mpr hw)
    let x : Trace := fun i ↦ decide (i ∈ X)
    have eq : {i | x i = true} = X := by ext; simp [x]
    exact ⟨x, (trace_iff H E hf x).mp (eq.symm ▸ hx)⟩
  · intro hc g _ hw
    choose tests hs he using fun i ↦ decode (g i)
    obtain ⟨x, hx⟩ := hc tests hs ((finite_iff H E he).mp hw)
    exact ⟨_, Set.mem_univ _, (trace_iff H E he x).mpr hx⟩

noncomputable def asWord (s : ℕ) : Word :=
  observePrefix (fun i ↦ decide (znth s i = 1)) (lh s)

theorem dense_word (D : Dense full) (i : ℕ) :
    asWord (D.d i) = word i ∧ Represents (D.f i) (begins (word i)) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero =>
      rw [D.nil, D.taut, word]
      exact ⟨by simp [asWord, observePrefix], .not (.and .atom (.not .atom))⟩
    | succ k =>
      let m := k / 2
      let b := k % 2
      have e : k = m + m + b := by unfold m b; omega
      have hb : Bit b := by unfold Bit b; omega
      obtain ⟨_, hl, hz, hn, hf⟩ := D.cons m b hb
      have he : m + m + b + 1 = k + 1 := by omega
      rw [he] at hl hz hn hf
      obtain ⟨hw, hp⟩ := ih m (by unfold m; omega)
      rw [word]
      constructor
      · change asWord _ = (b == 1) :: word m
        rw [← hw]
        unfold asWord observePrefix
        rw [hl, List.ofFn_succ]
        congr 1
        · rcases hb with h | h <;> simp [hz, h]
        · exact congrArg List.ofFn (funext fun j ↦ by simp [hn j.val j.isLt])
      · rw [hf, begins]
        refine .and ?_ (.next hp)
        change Represents (literalBit b) (literal (b == 1))
        rcases hb with h | h
        · simp [h, literalBit, literal]
          exact .not .atom
        · simp [h, literalBit, literal]
          exact .atom

theorem word_encoder (D : Dense full) :
    ∃ enc ∈ full.funs, ∀ w : Word, enc (D.d (code w)) = code w ∧ asWord (D.d (code w)) = w := by
  obtain ⟨enc, hm, he, _⟩ := D.encoder
  exact ⟨enc, hm, fun w ↦ ⟨he _, (dense_word D (code w)).1.trans (word_code w)⟩⟩

def asTree (T : Word → Bool) : Set ℕ :=
  {s | IsBinarySeq s ∧ T (asWord s) = true}

theorem forbidden_tests (D : Dense full) (T : Word → Bool) (i : ℕ) :
    Represents (forbidden D (asTree T) i) (testsOf T i) := by
  obtain ⟨hw, hp⟩ := dense_word D i
  have hd : IsBinarySeq (D.d i) := D.binary i
  have ht : D.d i ∈ asTree T ↔ T (word i) = true := by simp [asTree, hd, hw]
  unfold forbidden testsOf
  split
  · rename_i h
    rw [ite_eq_left (ht.mp h)]
    exact .not (.and .atom (.not .atom))
  · rename_i h
    rw [ite_eq_right (mt ht.mpr h)]
    exact .not hp

theorem forbidden_common (D : Dense full) (T : Word → Bool) (x : Trace) :
    Common H E (forbidden D (asTree T)) {i | x i = true} ↔ Path T x :=
  (trace_iff H E (forbidden_tests D T) x).trans (testsOf_path T x)

end ReverseMath.Monitor.Bridge
