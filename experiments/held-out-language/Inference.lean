import NewCrossing
import Applications.Stack.Sampling

/-! Apply the sampling analysis to the extended weaving vocabulary. -/
namespace Weaving.Inference
open FirstOrderCompiler FirstOrderRelations StackMachine.Sampling StackMachine.PeriodicRows
open Sampling NewCrossing

/-- Any deterministic unary operation preserves identical inputs. -/
def strict : Fact → Fact
  | .same => .same
  | _ => .unknown

def plus : Fact → Fact → Fact
  | .same, .same => .same
  | .unknown, _ | _, .unknown => .unknown
  | _, _ => .residue

def bit : Fact → Fact
  | .unknown => .unknown
  | _ => .same

def step : {a b : Ty} → Extended Mark a b → Val Fact a → Val Fact b
  | _, _, .old (.lit _), _ => .same
  | _, _, .old .add, (x, y) => plus x y
  | _, _, .old .parity, x => bit x
  | _, _, .clip, x => strict x
  | _, _, .user .invertSquare, x => x
  | _, _, .user .highlightTwo, x => strict x

def name : {a b : Ty} → Extended Mark a b → String
  | _, _, .old (.lit n) => s!"literal {n}"
  | _, _, .old .add => "sum"
  | _, _, .old .parity => "parity"
  | _, _, .clip => "clip"
  | _, _, .user .invertSquare => "invertSquare"
  | _, _, .user .highlightTwo => "highlightTwo"

theorem strict_ok (f : Nat → Nat) (x : Fact) (a b : Nat) :
    x.Holds 1 a b → (strict x).Holds 1 (f a) (f b) := by
  cases x
  · exact congrArg f
  · exact fun _ => trivial
  · exact fun _ => trivial

theorem plus_ok (x y : Fact) (a b c d : Nat) :
    x.Holds 1 a b → y.Holds 1 c d → (plus x y).Holds 1 (a+c) (b+d) := by
  cases x <;> cases y <;> simp [plus, Fact.Holds] <;>
    intro h k <;> simp [Nat.add_mod, h, k]

theorem valid : Compatible (compareAt 1) step (pairedMeaning op op) := by
  intro a b p x y h
  cases p with
  | clip => exact strict_ok (fun n => min n 2) x y.1 y.2 h
  | user u =>
    cases u with
    | highlightTwo => exact strict_ok (applyMark .highlightTwo) x y.1 y.2 h
    | invertSquare =>
      change x.Holds 1 y.1 y.2 at h
      change x.Holds 1 (y.1*y.1+1) (y.2*y.2+1)
      cases x with
      | same => exact congrArg (fun n : Nat => n*n+1) h
      | unknown => trivial
      | residue =>
        change y.1 % 2 = y.2 % 2 at h
        change (y.1*y.1+1) % 2 = (y.2*y.2+1) % 2
        rw [Nat.add_mod (y.1*y.1), Nat.add_mod (y.2*y.2), Nat.mul_mod y.1, Nat.mul_mod y.2, h]
  | old u =>
    cases u with
    | lit _ => rfl
    | add => exact plus_ok x.1 x.2 y.1.1 y.1.2 y.2.1 y.2.2 h.1 h.2
    | parity =>
      change x.Holds 1 y.1 y.2 at h
      change (bit x).Holds 1 (y.1 % 2) (y.2 % 2)
      cases x with
      | same => exact congrArg (· % 2) h
      | residue => exact h
      | unknown => trivial

def rules : Rules op 1 := ⟨step, valid, name⟩

end Weaving.Inference

namespace Weaving.Inference
open FirstOrderCompiler FirstOrderRelations StackMachine.Sampling StackMachine.PeriodicRows
open Sampling NewCrossing

abbrev Crossing := Cell (Extended Mark) [.base] .base

def inferFor (c : Crossing) :=
  validate rules .clip (fun _ => rfl) c (report rules c)

theorem row : inferFor highlightRow = some rowSampler := rfl

def inverted : Crossing := crossingAt .invertSquare sample.body

theorem column : inferFor inverted = some (invert sample.body) := rfl

example : report rules highlightRow =
    (.same, [⟨"highlightTwo", [.same], [.same]⟩, ⟨"parity", [.same], [.same]⟩]) := by decide

example : check rules spike (report rules highlightRow) = false ∧
    check rules spike (report rules spike) = false := by decide

example : check rules highlightRow (.same, []) = false := by decide

def ignored : Crossing :=
  .letE spike (.prim (.old .parity) (.var (.there .here)))

example : report rules ignored = (.same,
    [⟨"highlightTwo", [.residue], [.unknown]⟩, ⟨"parity", [.unknown], [.unknown]⟩,
     ⟨"parity", [.residue], [.same]⟩]) ∧ (inferFor ignored).isSome := by decide

/-- This analysis forgets that the two unknown summands are equal. -/
def doubled : Crossing :=
  .letE spike (.prim (.old .parity) (.prim (.old .add) (.pair (.var .here) (.var .here))))

example : (inferFor doubled).isSome = false := by decide

theorem cancellation (ρ : Val Nat (context [.base])) (i j : Nat) :
    eval op doubled ((ρ, i), j) = 0 := by
  let n := eval op spike ((ρ, i), j)
  change (n+n) % 2 = 0
  rw [← Nat.two_mul, Nat.mul_mod_right]

def missed : Sampler op doubled := twoColumns applyMark (by
  intro ρ i j _
  rw [cancellation, cancellation])

/-- Use the bound count three times. Inverting its double contributes one modulo two. -/
def repeatUse : Crossing :=
  .letE (embed sample.body)
    (.prim (.old .parity) (.prim (.old .add)
      (.pair (.var .here) (.prim (.user .invertSquare)
        (.prim (.old .add) (.pair (.var .here) (.var .here)))))))

def twice (c : Crossing) : Crossing :=
  Term.subst (Term.liftSub (Term.liftSub doubleInput)) c

example : (inferFor repeatUse).isSome ∧ (inferFor (twice repeatUse)).isSome ∧
    check rules (twice repeatUse) (report rules repeatUse) = false := by decide

/-- The outer input occurs inside the let body alongside the locally bound column. -/
def inside : Crossing :=
  .letE (.var .here)
    (.prim (.old .parity) (.prim (.old .add)
      (.pair (.var .here) (.var (.there (.there (.there .here)))))))

example : (inferFor (twice inside)).isSome ∧
    eval op inside ((((), 3), 2), 1) = 0 ∧
    eval op (twice inside) ((((), 3), 2), 1) = 1 := by decide

def auto (c : Crossing) (k : Nat) :=
  materialize (.var .here) (embed width) (inferFor c) ((), k)

def full (c : Crossing) (k : Nat) :=
  materialize (op := op) (cell := c) (.var .here) (embed width) none ((), k)

theorem fallback (k : Nat) : auto spike k = ordinary k := by
  unfold auto
  rw [no_sampler (inferFor spike)]
  rfl

theorem same_output (c : Crossing) (k : Nat) :
    (auto c k).1.expand = (full c k).1.expand :=
  StackMachine.PeriodicRows.fallback _ _ _ _ (triangular applyMark)

theorem reads (c : Crossing) (k i j : Nat) :
    (auto c k).1.read i j =
      if j < i+1 then
        if i < k then (some (eval op c ((((), k), i), j)), if (inferFor c).isSome then 4 else 3)
        else (none, 2)
      else (none, 1) :=
  read_eq _ _ _ _ (triangular applyMark) i j

def after (k : Nat) :=
  materialize (Term.subst doubleInput (.var .here)) (embed width)
    (inferFor (twice repeatUse)) ((), k)

theorem change_input (k : Nat) :
    (after k).1.expand = (auto repeatUse (k+k)).1.expand := by
  have a : inferFor (twice repeatUse) =
      (inferFor repeatUse).map (fun s => s.subst op doubleInput) := rfl
  unfold after
  rw [a]
  exact expand_subst (.var .here) (embed width) (inferFor repeatUse)
    (triangular applyMark) doubleInput ((), k)

example : (after 2).1.read 2 1 = (some 0, 4) ∧
    (auto repeatUse 3).1.read 2 1 = (some 1, 4) := by decide

def charges (c : Crossing) (k : Nat) :=
  let p := report rules c
  (p.2.length, check rules c p, (full c k).2, (auto c k).2, (auto c k).1.read 2 1)

example : charges highlightRow 4 = (2, true, 28, 26, some 1, 4) := by decide
example : charges spike 4 = (2, false, 28, 28, some 0, 3) := by decide
example : charges ignored 4 = (3, true, 38, 33, some 1, 4) := by decide
example : charges doubled 4 = (4, false, 48, 48, some 0, 3) := by decide
example : charges inverted 4 = (4, true, 48, 40, some 0, 4) := by decide
example : charges repeatUse 4 = (6, true, 68, 54, some 0, 4) := by decide
example : (report rules (twice repeatUse)).2.length = 7 := by decide

/-- Charge each transfer dispatch, materializer dispatch and reader operation once. -/
def prepared (n : Nat) :=
  let p := report rules repeatUse
  let t := auto repeatUse 4
  p.2.length + (StackMachine.Sampling.replay rules repeatUse p).2 + t.2 + n*(t.1.read 2 1).2

def baseline (n : Nat) :=
  let t := full repeatUse 4
  t.2 + n*(t.1.read 2 1).2

theorem profitable (n : Nat) : prepared n < baseline n ↔ n < 2 := by
  have h : (report rules repeatUse).2.length = 6 := by decide
  have g : (StackMachine.Sampling.replay rules repeatUse (report rules repeatUse)).2 = 6 := by decide
  have a : (auto repeatUse 4).2 = 54 := by decide
  have b : (full repeatUse 4).2 = 68 := by decide
  have c : ((auto repeatUse 4).1.read 2 1).2 = 4 := by decide
  have d : ((full repeatUse 4).1.read 2 1).2 = 3 := by decide
  simp only [prepared, baseline, h, g, a, b, c, d]
  omega

example : prepared 3 = 78 ∧ baseline 3 = 77 := by decide

end Weaving.Inference
