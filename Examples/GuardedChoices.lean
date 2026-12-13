import SquareKit.FirstOrderDisplay
import Examples.NestedSetting
import Examples.FlagPacket

/-! Extend the two-stage setting by a choice that detects both previous bits. -/
namespace SquareKit.GuardedChoices
open Internal.FiniteSetting Internal.NestedSetting Examples.NestedSetting

abbrev Two := Nested first second

def third : Presentation Two := ⟨fun x => x.1.2.isLeft = x.2.isLeft⟩

def neither : Two := ⟨⟨1, .inr ()⟩, .inr ()⟩
def firstOnly : Two := ⟨⟨1, .inl ⟨Nat.zero_lt_succ 0⟩⟩, .inr ()⟩
def both : Two := ⟨⟨1, .inl ⟨Nat.zero_lt_succ 0⟩⟩, .inl ⟨rfl⟩⟩

example : third.Parameter neither ∧ ¬ third.Parameter firstOnly ∧ third.Parameter both :=
  ⟨rfl, (Ne.symm Bool.false_ne_true), rfl⟩

theorem no_last : ¬ ∃ f : Nat → Bool → Prop, ∀ x : Two,
    third.Parameter x ↔ f x.1.1 x.2.isLeft := by
  rintro ⟨f, h⟩
  exact (Ne.symm Bool.false_ne_true) ((h firstOnly).mpr ((h neither).mp rfl))

theorem no_first : ¬ ∃ f : Nat → Bool → Prop, ∀ x : Two,
    third.Parameter x ↔ f x.1.1 x.1.2.isLeft := by
  rintro ⟨f, h⟩
  exact (Ne.symm Bool.false_ne_true) ((h firstOnly).mpr ((h both).mp rfl))

theorem no_fixed : ¬ ∃ f : Nat → Prop, ∀ x : Two, third.Parameter x ↔ f x.1.1 := by
  rintro ⟨f, h⟩
  exact no_last ⟨fun n _ => f n, h⟩

open FirstOrderCompiler FlagPacket
open FirstOrderCompiler.Display (Point Valid)
open FirstOrderCompiler.Term (Sub subst)

abbrev base : Display Prim [.base] := .input
abbrev Expr (Γ : Ctx) := Term Prim Γ .base

variable {Γ : Ctx}
def zero : Expr Γ := .prim .zero .unit
def inc (x : Expr Γ) : Expr Γ := .prim (.old .succ) x
def one : Expr Γ := inc zero
def mux (x lo hi : Expr Γ) : Expr Γ := .prim .mux (.pair x (.pair lo hi))
def newest : Expr (.base :: Γ) := .var .here
def choice (x : Expr Γ) : Expr Γ := mux x one (inc one)

/-- A false guard leaves just 0. A true guard admits either 0 or 1. -/
def stage1 := base.extend (choice newest)
def stage2 := stage1.extend (choice newest)
abbrev Slots : Ctx := [.base, .base, .base]

def n : Expr Slots := .var (.there (.there .here))
def a : Expr Slots := .var (.there .here)
def b : Expr Slots := newest

def agreement : Expr Slots :=
  mux a (mux b (inc one) one) (mux b one (inc one))

def stage3 := stage2.extend agreement
def stage4 := stage3.extend (choice newest)

def encode (x : Two) : Val Nat (context Slots) :=
  ((((), x.1.1), bit x.1.2.isLeft), bit x.2.isLeft)

theorem legal (x : Two) : Valid interpret stage2 (encode x) := by
  rcases x with ⟨⟨k, i⟩, j⟩
  cases i with
  | inl h =>
    have hk : 0 < (k : Nat) := h.down
    cases k with
    | zero => exact (Nat.lt_irrefl _ hk).elim
    | succ k =>
      cases j
      · exact ⟨⟨trivial, Nat.lt_succ_self 1⟩, Nat.lt_succ_self 1⟩
      · exact ⟨⟨trivial, Nat.lt_succ_self 1⟩, Nat.zero_lt_succ 1⟩
  | inr =>
    cases j with
    | inl h => exact (Bool.false_ne_true h.down).elim
    | inr =>
      refine ⟨⟨trivial, ?_⟩, Nat.zero_lt_succ 0⟩
      cases k
      · exact Nat.zero_lt_succ 0
      · exact Nat.zero_lt_succ 1

def point (x : Two) : Point interpret stage2 := ⟨_, legal x⟩

theorem admit_third (x : Two) :
    Valid interpret stage3 (encode x, 1) ↔ third.Parameter x := by
  change (Valid interpret stage2 (encode x) ∧ 1 < eval interpret agreement (encode x)) ↔ _
  rw [and_iff_right (legal x)]
  change (1 < eval interpret agreement ((((), x.1.1), bit x.1.2.isLeft), bit x.2.isLeft)) ↔
    x.1.2.isLeft = x.2.isLeft
  cases x.1.2.isLeft <;> cases x.2.isLeft <;>
    simp [eval, agreement, a, b, newest, mux, inc, one, zero, bit, lookup, interpret, LanguagePacket.denote]

example : Valid interpret stage4 ((encode both, 1), 1) :=
  ⟨(admit_third both).mpr rfl, Nat.lt_succ_self 1⟩

example : ¬ Valid interpret stage4 ((encode both, 0), 1) :=
  fun h => Nat.lt_irrefl 1 h.2

def size : Expr Slots := mux b one (inc (inc n))
def dataTerm : Expr Slots := mux b zero (inc n)

def chosen : Display.Section interpret stage2 size where
  body := dataTerm
  valid x := by
    rcases x with ⟨⟨⟨⟨_, k⟩, i⟩, j⟩, _⟩
    cases j
    · exact Nat.zero_lt_succ 0
    · exact Nat.lt_succ_self (k+1)

/-- The dependent packet agrees for every legally formed earlier pair. -/
theorem old_payload (x : Two) :
    chosen.observe (point x) =
      (⟨if x.2.isLeft then x.1.1 + 2 else 1, payloadChoice x⟩ : (k : Nat) × Fin k) := by
  rcases x with ⟨⟨k, i⟩, j⟩
  cases j <;> rfl

private theorem possible (k i j : Nat)
    (h : (True ∧ i < if k = 0 then 1 else 2) ∧ j < if i = 0 then 1 else 2) :
    (i = 0 ∧ j = 0) ∨ (0 < k ∧ i = 1 ∧ (j = 0 ∨ j = 1)) := by
  split_ifs at h <;> omega

/-- There are no additional admitted two-choice states. -/
theorem all_points (x : Point interpret stage2) : ∃ y, point y = x := by
  rcases x with ⟨⟨⟨⟨⟨⟩, k⟩, i⟩, j⟩, h⟩
  rcases possible k i j h with ⟨hi, hj⟩ | ⟨hk, hi, hj⟩
  · subst i j
    exact ⟨⟨⟨k, .inr ()⟩, .inr ()⟩, rfl⟩
  · subst i
    rcases hj with h0 | h1
    · subst j
      exact ⟨⟨⟨k, .inl ⟨hk⟩⟩, .inr ()⟩, rfl⟩
    · subst j
      exact ⟨⟨⟨k, .inl ⟨hk⟩⟩, .inl ⟨rfl⟩⟩, rfl⟩

end SquareKit.GuardedChoices
