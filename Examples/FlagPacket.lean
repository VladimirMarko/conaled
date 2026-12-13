import Examples.IndependentPacket
import SquareKit.FirstOrder

/-! A three-input test for computing the payload from a bit. -/
namespace SquareKit.FlagPacket
open FirstOrderCompiler LanguagePacket
open DependentPairSharedFragment (Packet)

abbrev Args : Ctx := [.base, .base]
abbrev Fields := Ty.prod .base .base

section Obstruction
open FirstOrderRelations

/-- One pair covers at most two possible values. Each occurrence in a
product gets its own pair, including intermediate products under let. -/
abbrev two : Relational.RelRep := ⟨Nat × Nat, Nat, fun r n => n = r.1 ∨ n = r.2⟩

def twoOps : Primitives two Op denote where
  impl := fun {_ _} p => match p with
    | .succ => fun (x, y) => (x+1, y+1)
    | .twice => fun (x, y) => (2*x, 2*y)
  correct := by
    intro a b p r x h
    cases p with
    | succ => exact h.imp (congrArg Nat.succ) (congrArg Nat.succ)
    | twice => exact h.imp (congrArg (2 * ·)) (congrArg (2 * ·))

/-- A single compiled abstract result bounds every observation in the box.
This needs only primitive preservation of the two-value representation. -/
theorem two_values {P : Ty → Ty → Type}
    {m : {a b : Ty} → P a b → Val Nat a → Val Nat b}
    (ops : Primitives two P m) (t : Term P Args .base)
    (x y i j : Nat) :
    ∃ a b : Nat, ∀ n f : Nat, (n = x ∨ n = y) → (f = i ∨ f = j) →
      eval m t (((), n), f) = a ∨ eval m t (((), n), f) = b := by
  let box : (encoding two (context Args)).R := (((), (x, y)), (i, j))
  let out := (FirstOrderCompiler.compile (FirstOrderRelations.target two ops) t).impl box
  refine ⟨out.1, out.2, ?_⟩
  intro n f hn hf
  exact compile_preserves two ops t (r := box) (s := (((), n), f)) ⟨⟨trivial, hn⟩, hf⟩

private theorem three_values {a b : Nat} (h₀ : 0 = a ∨ 0 = b)
    (h₆ : 6 = a ∨ 6 = b) (h₅ : 5 = a ∨ 5 = b) : False := by omega

theorem no_flag (t : Term Op Args .base)
    (off : eval denote t (((), 5), 0) = 0)
    (on₆ : eval denote t (((), 5), 1) = 6)
    (on₅ : eval denote t (((), 4), 1) = 5) : False := by
  obtain ⟨a, b, h⟩ := two_values twoOps t 5 4 0 1
  have h₀ := h 5 0 (.inl rfl) (.inl rfl)
  have h₆ := h 5 1 (.inl rfl) (.inr rfl)
  have h₅ := h 4 1 (.inr rfl) (.inr rfl)
  rw [off] at h₀
  rw [on₆] at h₆
  rw [on₅] at h₅
  exact three_values h₀ h₆ h₅

end Obstruction

theorem no_flag_fields (t : Term Op Args Fields)
    (off : eval denote t (((), 5), 0) = (6, 0))
    (on₆ : eval denote t (((), 5), 1) = (6, 6))
    (on₅ : eval denote t (((), 4), 1) = (5, 5)) : False :=
  no_flag (.snd t) (congrArg Prod.snd off) (congrArg Prod.snd on₆) (congrArg Prod.snd on₅)

/-- One bit controls every test in this small source. Both branches
produce values of the same fiber at the computed index. -/
inductive Policy where
  | keep
  | zero
  | ifSet (yes no : Policy)
  deriving DecidableEq

def Policy.select (k : Nat) (b : Bool) : Policy → Fin (k + 2)
  | .keep => ⟨k, by omega⟩
  | .zero => ⟨0, by omega⟩
  | .ifSet yes no => if b then yes.select k b else no.select k b

def direct (p : Policy) (x : Nat) (b : Bool) : Packet :=
  ⟨x+1, p.select (x+1) b⟩

def gate := Policy.ifSet .keep .zero

example : direct gate 5 false = DependentPairSharedClient.wrongAnswer := rfl
example : direct gate 5 true = DependentPairSharedClient.answer := rfl

/-- The target reads its alternatives in numeric order, zero first. -/
inductive Wire where
  | loadKey
  | clear
  | mux (low high : Wire)

def emit : Policy → Wire
  | .keep => .loadKey
  | .zero => .clear
  | .ifSet yes no => .mux (emit no) (emit yes)

def Wire.quote : Wire → Policy
  | .loadKey => .keep
  | .clear => .zero
  | .mux low high => .ifSet high.quote low.quote

theorem quote_emit (p : Policy) : (emit p).quote = p := by
  induction p <;> simp_all [emit, Wire.quote]

/-- Repeated tests can agree on both bits while differing in source syntax. -/
def nested := Policy.ifSet gate .zero

example : ∀ x b, direct nested x b = direct gate x b := by
  intro x b
  cases b <;> rfl

example : (emit nested).quote ≠ (emit gate).quote := by decide

/-- Even observing just the top output on the empty stack suffices
to exclude every old program compiled from a FirstOrder term. -/
theorem no_old_program (t : Term Op Args Fields) :
    ¬ ∀ (x : Nat) (b : Bool),
      (StackMachine.run denote ((compile (StackMachine.target Op denote) t).code [])
        ((((), x), if b then 1 else 0), ())).1 = fields (direct gate x b) := by
  intro h
  have agree (x : Nat) (b : Bool) :
      eval denote t (((), x), if b then 1 else 0) = fields (direct gate x b) := by
    have step := StackMachine.compile_correct denote t [] (((), x), if b then 1 else 0) ()
    exact (congrArg Prod.fst step).symm.trans (h x b)
  exact no_flag_fields t (agree 5 false) (agree 5 true) (agree 4 true)

inductive Prim : Ty → Ty → Type
  | old {a b} : Op a b → Prim a b
  | zero : Prim .unit .base
  | mux : Prim (.prod .base Fields) .base

def interpret : {a b : Ty} → Prim a b → Val Nat a → Val Nat b
  | _, _, .old op, x => denote op x
  | _, _, .zero, _ => 0
  | _, _, .mux, (f, low, high) => if f = 0 then low else high

def bit (b : Bool) : Nat := if b then 1 else 0

theorem mux_bit (b : Bool) (low high : Nat) :
    interpret .mux (bit b, low, high) = if b then high else low := by
  cases b <;> rfl

/-- The latest variable names the shared successor, the next one the flag. -/
abbrev Body := Term Prim (.base :: Args) .base

def Wire.lower : Wire → Body
  | .loadKey => .var .here
  | .clear => .prim .zero .unit
  | .mux low high => .prim .mux (.pair (.var (.there .here)) (.pair low.lower high.lower))

theorem eval_policy (x k : Nat) (b : Bool) (p : Policy) :
    eval interpret (emit p).lower ((((), x), bit b), k) = (p.select k b).val := by
  induction p with
  | keep | zero => rfl
  | ifSet yes no hy hn =>
    change interpret .mux (bit b, eval interpret (emit no).lower ((((), x), bit b), k),
      eval interpret (emit yes).lower ((((), x), bit b), k)) = _
    rw [mux_bit, hy, hn]
    cases b <;> rfl

def lowerWire (w : Wire) : Term Prim Args Fields :=
  .letE (.prim (.old .succ) (.var (.there .here))) (.pair (.var .here) w.lower)

theorem eval_emit (p : Policy) (x : Nat) (b : Bool) :
    eval interpret (lowerWire (emit p)) (((), x), bit b) = fields (direct p x b) :=
  congrArg (fun y : Nat => (x+1, y)) (eval_policy x (x+1) b p)

def code (p : Policy) (tail : List Ty) :=
  (compile (StackMachine.target Prim interpret) (lowerWire (emit p))).code tail

theorem execute (p : Policy) (x : Nat) (b : Bool) {tail} (z : StackMachine.Stack Nat tail) :
    StackMachine.run interpret (code p tail) ((((), x), bit b), z) =
      (fields (direct p x b), z) := by
  unfold code
  rw [StackMachine.compile_correct, eval_emit]

/-- Only bit inputs reach the primitive interpreter. Without this guard
the mux would treat every nonzero flag as true, even an invalid 2. -/
def run (p : Policy) (x f : Nat) : Option Packet :=
  if f < 2 then
    recover (StackMachine.run interpret (code p []) ((((), x), f), ())).1
  else none

theorem run_bit (p : Policy) (x : Nat) (b : Bool) :
    run p x (bit b) = some (direct p x b) := by
  have h : bit b < 2 := by cases b <;> decide
  unfold run
  rw [ite_eq_left h, execute]
  exact recover_fields _

theorem run_eq_none_of_invalid (p : Policy) (x f : Nat) (h : 2 ≤ f) :
    run p x f = none := by
  simp [run, Nat.not_lt.mpr h]

example : run gate 5 0 = some DependentPairSharedClient.wrongAnswer := run_bit gate 5 false
example : run gate 5 1 = some DependentPairSharedClient.answer := run_bit gate 5 true
example : run gate 4 1 = some ⟨5, ⟨5, by decide⟩⟩ := run_bit gate 4 true
example : run gate 5 2 = none := run_eq_none_of_invalid _ _ _ (by decide)

example : run gate 5 0 ≠ run .keep 5 0 := by
  change run gate 5 (bit false) ≠ run .keep 5 (bit false)
  rw [run_bit, run_bit]
  decide

/-- The bound on the old primitives is genuinely lost at the new mux.
One abstract input has three distinguishable scalar results. -/
theorem mux_breaks_two (ops : FirstOrderRelations.Primitives two Prim interpret) : False := by
  let box : (FirstOrderRelations.encoding two (.prod .base Fields)).R :=
    ((0, 1), (0, 0), (6, 5))
  have h₀ := ops.correct .mux (r := box) (s := (0, 0, 6))
    ⟨.inl rfl, .inl rfl, .inl rfl⟩
  have h₆ := ops.correct .mux (r := box) (s := (1, 0, 6))
    ⟨.inr rfl, .inl rfl, .inl rfl⟩
  have h₅ := ops.correct .mux (r := box) (s := (1, 0, 5))
    ⟨.inr rfl, .inl rfl, .inr rfl⟩
  let out : Nat × Nat := ops.impl .mux box
  exact three_values h₀ h₆ h₅

section NativeBody
open DependentPairPresentations
open DependentPairTheoryTransport (m)

/-- A fresh control expression supplies the newest variable of a fixed
open native body. Only the body belongs to the old native language. -/
def successor : Input := .successor (.var m)

def quotation (w : Wire) : Policy × EExpr IndependentPacket.Slots :=
  (w.quote, IndependentPacket.target (IndependentPacket.indexCode successor))

/-- The body supplied with the control has the original dependent
elimination type, including the first projection in the motive. -/
noncomputable def typedBody (w : Wire) :
    DependentTheoryMaps.Derivation DependentPairJudgments.eliminationPresentation
      (fun _ => Empty)
      (DependentPairJudgments.Judgment.term
        ((IndependentPacket.inputs successor).map projectionToElimination) (quotation w).2
        (projectionToElimination.act (IndependentPacket.fiber successor))) :=
  IndependentPacket.typedTarget successor

theorem exact_quote (p : Policy) :
    quotation (emit p) =
      (p, projectionToElimination.act (IndependentPacket.source successor)) := by
  rw [quotation, quote_emit, IndependentPacket.exact_quote]

/-- Feeding the selected value to the original typed body and running
the fused program give identical fields on every stack. -/
theorem execute_body (p : Policy) (x : Nat) (b : Bool) {tail} (z : StackMachine.Stack Nat tail) :
    StackMachine.run interpret (code p tail) ((((), x), bit b), z) =
      StackMachine.run denote (IndependentPacket.machine successor tail)
        ((((), x), (p.select (x+1) b).val), z) := by
  rw [execute, IndependentPacket.execute]
  rfl

end NativeBody
end SquareKit.FlagPacket
