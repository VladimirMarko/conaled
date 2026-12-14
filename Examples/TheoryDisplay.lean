import Examples.TheoryMaps
import SquareKit.FirstOrderDisplay

/-! Interpret the legal finite environments as a two-slot display over
naturals. Each whole expression is a primitive of this adapter, with its
original compiled semantics. No extension of the file grammar is needed. -/
namespace SquareKit.FiniteTheory.AsDisplay
open FirstOrderCompiler
open FirstOrderCompiler.Term (Sub)

inductive Prim (σ : Vocabulary) : Ty → Ty → Type where
  | bound : Prim σ .base .base
  | program (p : Program σ) : Prim σ (.prod .base .base) .base

variable {n : Nat} {σ : Vocabulary}

def cap (k : Value n → Nat) (x : Nat) : Nat :=
  if h : x < n + 1 then k ⟨x,h⟩ else 0

private def read (x : Nat) : Value n :=
  if h : x < n + 1 then ⟨x,h⟩ else 0

def interpret (k : Value n → Nat) (M : Model n) :
    {a b : Ty} → Prim σ a b → Val Nat a → Val Nat b
  | _, _, .bound, x => cap k x
  | _, _, .program p, (x,v) => (run M p (read x) (read v)).val

def inputs : Display (Prim σ) Inputs :=
  Display.input.extend (.prim .bound (.var .here))

def size : Term (Prim σ) Inputs .base := .prim .bound (.var (.there .here))

def call (p : Program σ) : Term (Prim σ) Inputs .base :=
  .prim (.program p) (.pair (.var (.there .here)) (.var .here))

def raw (s : Change σ) : Sub (Prim σ) Inputs Inputs :=
  Sub.pair (Sub.pair Sub.terminal (call s.state)) (call s.pick)

variable {k : Value n → Nat} {M : Model n}

theorem cap_val (x : Value n) : cap k x.val = k x := by
  simp only [cap, dite_eq_left x.isLt]

theorem call_val (p : Program σ) (x v : Value n) :
    eval (interpret k M) (call p) (((), x.val), v.val) = (run M p x v).val := by
  change (run M p (read x.val) (read v.val)).val = _
  simp only [read, dite_eq_left x.isLt, dite_eq_left v.isLt]

theorem pull (s : Change σ) (x v : Value n) :
    Sub.pull (interpret k M) (raw s) (((), x.val), v.val) =
      (((), (run M s.state x v).val), (run M s.pick x v).val) := by
  simp only [raw, Sub.pull_pair]
  rw [call_val (k := k) (M := M) s.state x v, call_val (k := k) (M := M) s.pick x v]

abbrev Point (σ : Vocabulary) (k : Value n → Nat) (M : Model n) :=
  Display.Point (interpret k M) (inputs (σ := σ))

def point (σ : Vocabulary) (M : Model n) (x v : Value n) (hv : v.val < k x) :
    Point σ k M :=
  ⟨(((), x.val), v.val), trivial, show v.val < cap k x.val by rw [cap_val]; exact hv⟩

theorem represent (small : ∀ x, k x ≤ n + 1) (p : Point σ k M) :
    ∃ (x v : Value n) (hv : v.val < k x), p = point σ M x v hv := by
  rcases p with ⟨⟨⟨_, x⟩, v⟩, h⟩
  have hv : v < cap k x := h.2
  have hx : x < n + 1 := by
    by_contra hx
    simp [cap, hx] at hv
  rw [cap, dite_eq_left hx] at hv
  exact ⟨⟨x,hx⟩, ⟨v,Nat.lt_of_lt_of_le hv (small _)⟩, hv, rfl⟩

theorem valid_iff (small : ∀ x, k x ≤ n + 1) (s : Change σ) :
    s.Valid k M ↔ ∀ p : Point σ k M,
      Display.Valid (interpret k M) (inputs (σ := σ)) (Sub.pull (interpret k M) (raw s) p.val) := by
  rw [Change.valid_iff]
  constructor
  · intro good p
    obtain ⟨x, v, hv, rfl⟩ := represent small p
    unfold point
    dsimp only
    rw [pull]
    refine ⟨trivial, ?_⟩
    change (run M s.pick x v).val < cap k (run M s.state x v).val
    rw [cap_val]
    exact good x v hv
  · intro good x v hv
    have witness := good (point σ M x v hv)
    unfold point at witness
    dsimp only at witness
    rw [pull] at witness
    rw [← cap_val (k := k) (run M s.state x v)]
    exact witness.2

variable {s t : Change σ}

def asMap (small : ∀ x, k x ≤ n + 1) (h : s.Valid k M) :
    Display.Map (interpret k M) (inputs (σ := σ)) inputs :=
  ⟨raw s, (valid_iff small s).mp h⟩

theorem act (small : ∀ x, k x ≤ n + 1) (h : s.Valid k M)
    (x v : Value n) (hv : v.val < k x) :
    (asMap small h).act (point σ M x v hv) =
      point σ M _ _ (Change.valid_iff.mp h x v hv) :=
  Subtype.ext (pull s x v)

theorem act_comp (small : ∀ x, k x ≤ n + 1) (hs : s.Valid k M) (ht : t.Valid k M)
    (p : Point σ k M) :
    (asMap small (hs.comp ht)).act p = ((asMap small hs).comp (asMap small ht)).act p := by
  obtain ⟨x,v,hv,rfl⟩ := represent small p
  rw [Display.Map.act_comp, act, act, act]
  apply Subtype.ext
  change (((), (run M (s.comp t).state x v).val), (run M (s.comp t).pick x v).val) = _
  simp only [Change.comp, run_substitute]
  rfl

def sectionOf (small : ∀ x, k x ≤ n + 1) {p : Program σ} (hp : Closed k M p) :
    Display.Section (interpret k M) (inputs (σ := σ)) size where
  body := call p
  valid point₁ := by
    obtain ⟨x,v,hv,rfl⟩ := represent small point₁
    change eval (interpret k M) (call p) (((), x.val), v.val) < cap k x.val
    rw [call_val (k := k) (M := M) p x v, cap_val, run_eq]
    exact hp x v hv

def observe (small : ∀ x, k x ≤ n + 1) {p : Program σ} (hp : Closed k M p)
    (x v : Value n) (hv : v.val < k x) :=
  (sectionOf small hp).observe (point σ M x v hv)

theorem result (small : ∀ x, k x ≤ n + 1) {p : Program σ} (hp : Closed k M p)
    (x v : Value n) (hv : v.val < k x) :
    (observe small hp x v hv).1 = k x ∧
    (observe small hp x v hv).2.val = (run M p x v).val :=
  ⟨cap_val x, call_val p x v⟩

theorem reindex (small : ∀ x, k x ≤ n + 1) (h : s.Valid k M) {p : Program σ}
    (hp : Closed k M p) (x v : Value n) (hv : v.val < k x) :
    ((sectionOf small hp).reindex (asMap small h)).observe (point σ M x v hv) =
      observe small hp _ _ (Change.valid_iff.mp h x v hv) := by
  rw [Display.Section.observe_reindex, act]
  rfl

end SquareKit.FiniteTheory.AsDisplay
