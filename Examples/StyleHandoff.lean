import Examples.StylePrefix

/-! Serialized activation. Only the owner chooses the journal against
which preparation is validated. The phase and its data commit together. -/
namespace StyleRepair.Publication.Handoff
open Durability Durability.Publication Evolution Evidence Switch

inductive Phase (A B : Type) where
  | first (old : A)
  | last (active : B)

abbrev Owner := Phase Exact.Journal Flags
abbrev Reference := Phase Log Book

inductive Action where
  | offer (a : Exact.Attempt)
  | activate (job : Prepared) (cut : Cut)

inductive Reply where
  | decision (d : Decision)
  | stale
  | interrupted
  | switched
  | already
  deriving Repr, DecidableEq

def commit {A B : Type} (j : A) (g : B) : Cut → Reply × Phase A B
  | .beforeCommit => (.interrupted,.first j)
  | .beforeAck => (.interrupted,.last g)
  | .complete => (.switched,.last g)

def step : Owner → Action → Reply × Owner
  | .first j, .offer a =>
    let t := Exact.store j a.request a.packet a.cut
    (.decision t.1,.first t.2)
  | .last g, .offer a =>
    let t := deliver recover false g a.request a.packet a.cut
    (.decision t.1,.last t.2)
  | .first j, .activate p c =>
    match finish p j with
    | none => (.stale,.first j)
    | some g => commit j g c
  | .last g, .activate .. => (.already,.last g)

/-- The reference switches directly to the admitted values, consulting
only the job's base for the admission policy. -/
def spec : Reference → Action → Reply × Reference
  | .first h, .offer a =>
    let t := Shared.deliver h a.request a.packet a.cut
    (.decision t.1,.first t.2)
  | .last b, .offer a =>
    let t := Remote.spec b a.request a.packet a.cut
    (.decision t.1,.last t.2)
  | .first h, .activate p c =>
    if p.base <+: h.map Receipt.strip then commit h (h.map extract) c
    else (.stale,.first h)
  | .last b, .activate .. => (.already,.last b)

inductive Represents : Owner → Reference → Prop where
  | first (h : Log) : Represents (.first (h.map Receipt.strip)) (.first h)
  | last (g : Flags) : Represents (.last g) (.last (g.map (Evidence.decode recover)))

variable {s : Owner} {r : Reference}

theorem Represents.step_eq (h : Represents s r) (x : Action) :
    (step s x).1 = (spec r x).1 ∧ Represents (step s x).2 (spec r x).2 := by
  cases h with
  | first log =>
    cases x with
    | offer a =>
      simp only [step, spec, Exact.store_eq, Exact.publish_eq]
      exact ⟨trivial,.first _⟩
    | activate p c =>
      simp only [step, spec]
      by_cases ok : p.base <+: log.map Receipt.strip
      · rw [ite_eq_left ok, (finish_iff ..).mpr ⟨ok,rfl⟩]
        have eq := (decode_align (log.map Receipt.strip)).trans (extract_log log).symm
        rw [← eq]
        cases c <;> first | exact ⟨rfl,.first _⟩ | exact ⟨rfl,.last _⟩
      · have miss : finish p (log.map Receipt.strip) = none := by
          cases eq : finish p (log.map Receipt.strip) with
          | none => rfl
          | some => exact (ok ((finish_iff ..).mp eq).1).elim
        rw [ite_eq_right ok, miss]
        exact ⟨rfl,.first _⟩
  | last g =>
    cases x with
    | offer a =>
      simp only [step, spec, deliver_eq recover false recover_false]
      exact ⟨trivial,.last _⟩
    | activate => exact ⟨rfl,.last _⟩

def inspect (s : Owner) (k : Nat × Nat) :=
  match s with
  | .first j => Exact.reconstruct j k
  | .last g => Evidence.read recover g k

def inspectFull (r : Reference) (k : Nat × Nat) :=
  match r with
  | .first h => Exact.read h k
  | .last b => display b k

theorem Represents.read_eq (h : Represents s r) (k : Nat × Nat) :
    inspect s k = inspectFull r k := by
  cases h with
  | first log => exact Exact.reconstruct_eq log k
  | last g => exact Evidence.read_eq recover g k

def run {S : Type} (send : S → Action → Reply × S) (s : S) : List Action → List Reply × S
  | [] => ([],s)
  | x :: xs =>
    let t := send s x
    let u := run send t.2 xs
    (t.1 :: u.1,u.2)

theorem Represents.history (h : Represents s r) (xs : List Action) :
    (run step s xs).1 = (run spec r xs).1 ∧ Represents (run step s xs).2 (run spec r xs).2 := by
  induction xs generalizing s r with
  | nil => exact ⟨rfl,h⟩
  | cons x xs ih =>
    obtain ⟨reply,next⟩ := h.step_eq x
    obtain ⟨replies,final⟩ := ih next
    exact ⟨congrArg₂ List.cons reply replies,final⟩

theorem continued (h : Log) (xs : List Action) :
    let t := run step (.first (h.map Receipt.strip)) xs
    let u := run spec (.first h) xs
    t.1 = u.1 ∧ ∀ k, inspect t.2 k = inspectFull u.2 k := by
  have result := (Represents.first h).history xs
  exact ⟨result.1, result.2.read_eq⟩

theorem offers (j : Exact.Journal) (xs : List Exact.Attempt) :
    (run step (.first j) (xs.map Action.offer)).2 =
      .first (Exact.runAll Exact.store j xs).2 := by
  induction xs generalizing j with
  | nil => rfl
  | cons a xs ih => exact ih _

/-- Regardless of what the old writer commits during preparation, the
same job will activate on its next complete attempt while still in the
first phase. A prior interrupted check may have to redo suffix work. -/
theorem resume (p : Prepared) (xs : List Exact.Attempt) :
    let s := (run step (.first p.base) (xs.map Action.offer)).2
    let j := (Exact.runAll Exact.store p.base xs).2
    step s (.activate p .beforeCommit) = (.interrupted,s) ∧
    step s (.activate p .complete) = (.switched,.last (Switch.align j)) ∧
    step s (.activate p .beforeAck) = (.interrupted,.last (Switch.align j)) := by
  simp only [offers, step, finish_live, commit, and_self]

theorem active (g : Flags) (p : Prepared) (c : Cut) :
    step (.last g) (.activate p c) = (.already,.last g) := rfl

/-- Retrying activation after losing the acknowledgment preserves
intervening admissions, even if the offered job has changed. -/
theorem retry_active (g : Flags) (xs : List Action) (p : Prepared) (c : Cut) :
    let s := (run step (.last g) xs).2
    step s (.activate p c) = (.already,s) := by
  induction xs generalizing g with
  | nil => exact active ..
  | cons x xs ih =>
    cases x with
    | offer a => exact ih (deliver recover false g a.request a.packet a.cut).2
    | activate => exact ih g

end StyleRepair.Publication.Handoff
