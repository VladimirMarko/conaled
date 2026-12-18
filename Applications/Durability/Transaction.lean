import Applications.Durability.DiagnosticProjection
import Applications.Durability.Simulation

/-! Finite histories with overlapping intervals, committed observations and
private aborted or unfinished attempts. Transaction keys index all components. -/
namespace Durability.Transaction
open Interaction.Events

inductive Outcome
  | commit | abort | pending
  deriving DecidableEq

structure History (I : Type) where
  ids : List I
  unique : ids.Nodup
  status : I → Outcome
  start : I → Nat
  finish : I → Nat
  interval : ∀ i, start i ≤ finish i

variable {I S T V R : Type}

def History.commits (h : History I) := h.ids.filter fun i => h.status i == .commit

/-- A later entry cannot have finished strictly before an earlier one started. -/
def Respects (h : History I) (order : List I) : Prop :=
  order.Pairwise fun i j => h.start i ≤ h.finish j

abbrev Action (I S : Type) := I → S → S → Prop

def Witness (h : History I) (a : Action I S) (s t : S) (order : List I) : Prop :=
  order.Perm h.commits ∧ Interpret a order s t

def Serial (h : History I) (a : Action I S) (s t : S) : Prop :=
  ∃ order, Witness h a s t order

def Strict (h : History I) (a : Action I S) (s t : S) : Prop :=
  ∃ order, Witness h a s t order ∧ Respects h order

/-- Component-local effects. Identities and outcomes come from the shared history.
This rule admits no extra cross-component constraint. -/
def together (a : Action I S) (b : Action I T) : Action I (S × T) :=
  fun i x y => a i x.1 y.1 ∧ b i x.2 y.2

theorem joint (a : Action I S) (b : Action I T) (xs : List I) (s t : S × T) :
    Interpret (together a b) xs s t ↔
      Interpret a xs s.1 t.1 ∧ Interpret b xs s.2 t.2 := by
  induction xs generalizing s with
  | nil => simp [Interpret, Prod.ext_iff]
  | cons i xs ih =>
    simp only [Interpret, Relation.Comp, together, ih]
    constructor
    · rintro ⟨m, ⟨ha,hb⟩, h, k⟩
      exact ⟨⟨m.1,ha,h⟩,⟨m.2,hb,k⟩⟩
    · rintro ⟨⟨u,ha,h⟩,⟨v,hb,k⟩⟩
      exact ⟨(u,v),⟨ha,hb⟩,h,k⟩

theorem compatible (h : History I) (a : Action I S) (b : Action I T)
    (s t : S × T) (xs : List I) :
    Witness h (together a b) s t xs ↔
      Witness h a s.1 t.1 xs ∧ Witness h b s.2 t.2 xs := by
  simp only [Witness, joint]
  tauto

/-- The same order lifts through any local simulation preserving the requested
endpoint observation. Any extra legality checks must also follow at each step. -/
theorem hide {h : History I} {a : Action I S} {b : Action I T}
    {s t : S} {xs : List I} (w : Witness h a s t xs)
    (rel : S → T → Prop) (view : S → V) (visible : T → V)
    (agrees : ∀ x y, rel x y → view x = visible y)
    (step : ∀ i x x' y, rel x y → a i x x' → ∃ y', b i y y' ∧ rel x' y')
    {u : T} (start : rel s u) :
    ∃ v, Witness h b u v xs ∧ view t = visible v := by
  obtain ⟨v, run, last⟩ := interpret_simulation a b rel step xs start w.2
  exact ⟨v, ⟨w.1,run⟩, agrees t v last⟩

/-- A read determines the returned answer and the proposed patch. The patch
is installed into the current store, leaving other fields available. -/
structure Client (I S V R : Type) where
  read : I → S → V
  answer : I → V → R
  write : I → V → S → S
  seen : I → V
  reply : I → R

namespace Client
variable (c : Client I S V R)

/-- Sequential reference reads from the store produced by its predecessors. -/
def spec : Action I S := fun i s t =>
  c.seen i = c.read i s ∧ c.reply i = c.answer i (c.read i s) ∧
    t = c.write i (c.read i s) s

/-- Trust a private read only after validating it at publication. Abort and
pending expose neither a result nor a public write. -/
def publish (h : History I) : Action I S := fun i s t =>
  if h.status i = .commit then
    c.read i s = c.seen i ∧ c.answer i (c.seen i) = c.reply i ∧
      t = c.write i (c.seen i) s
  else t = s

theorem validate (h : History I) (xs : List I) {s t : S}
    (run : Interpret (c.publish h) xs s t) :
    Interpret c.spec (xs.filter fun i => h.status i == .commit) s t := by
  induction xs generalizing s with
  | nil => exact run
  | cons i xs ih =>
    obtain ⟨m, act, rest⟩ := run
    by_cases e : h.status i = .commit
    · simp only [publish,e,ite_true] at act
      rw [List.filter_cons_of_pos (by simp [e])]
      exact ⟨m, ⟨act.1.symm, by rw [act.1, act.2.1], by rw [act.1, act.2.2]⟩, ih rest⟩
    · simp [publish,e] at act
      subst m
      simpa [e] using ih rest

theorem strict (h : History I) {s t : S}
    (ordered : h.ids.Pairwise fun i j => h.finish i ≤ h.finish j)
    (run : Interpret (c.publish h) h.ids s t) : Strict h c.spec s t := by
  refine ⟨h.commits, ⟨.refl _, c.validate h _ run⟩, ?_⟩
  exact (ordered.imp fun {i _} e => (h.interval i).trans e).filter _

end Client

/-- Storage preserves the chosen order if the log publishes precisely that
order of keys. The protocol supplies persistence, never the serial witness. -/
theorem durable {P : Type} {events : List (Event P)} {s t : Machine P}
    {a : Abstract P} (rel : Related s a) (empty : a.history = [])
    (run : Interpret Step events s t)
    {h : History (Nat × Nat)} {op : Action (Nat × Nat) S} {x y : S}
    (legal : Witness h op x y ((Diagnostic.committedRecords events).map Record.key)) :
    ∃ b, Related t b ∧ Witness h op x y (b.history.map Record.key) := by
  obtain ⟨b, script, last⟩ := script_simulation events rel run
  exact ⟨b, last, by simpa [Diagnostic.source_history script, empty] using legal⟩

end Durability.Transaction
