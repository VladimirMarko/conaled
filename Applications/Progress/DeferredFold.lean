import SquareKit.BoundedRefinement
import SquareKit.SeededClock

/-! Split a left fold between loading a letter and applying its action.
A logical reader can also account for a prefix before physical consumption. -/
namespace DeferredFold
open PartialLoop PartialLoop.RelRefinement

variable {A S : Type} (step : S → A → S)
abbrev Cursor (A S : Type) := List A × S

def next : Cursor A S → S ⊕ Cursor A S
  | ([],s) => .inl s
  | (x::xs,s) => .inr (xs, step s x)

def body : Body (Cursor A S) S (Cursor A S) :=
  .branch (next step) (.done id) (.jump id)

theorem decision (t : Cursor A S) : denote (body step) t = next step t := by
  simp only [body,denote]
  cases next step t <;> rfl

def finish (t : Cursor A S) := t.1.foldl step t.2

theorem unique (f : Cursor A S → S)
    (law : ∀ t, Sum.elim id f (next step t) = f t) :
    f = finish step := by
  funext ⟨xs,s⟩
  induction xs generalizing s with
  | nil => exact (law ([],s)).symm
  | cons x xs ih => exact (law (x::xs,s)).symm.trans (ih _)

theorem delivers (xs : List A) (s : S) :
    run (body step) (xs.length+1) (.inr (xs,s)) = .inl (xs.foldl step s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [tick,decision]
    exact ih _

inductive Machine (A S : Type) where
  | ready (xs : List A) (s : S)
  | loaded (x : A) (xs : List A) (s : S)
  deriving Repr, DecidableEq

open Machine

def physical : Machine A S → S ⊕ Machine A S
  | ready [] s => .inl s
  | ready (x::xs) s => .inr (loaded x xs s)
  | loaded x xs s => .inr (ready xs (step s x))

def split : Body (Machine A S) S (Machine A S) :=
  .branch (physical step) (.done id) (.jump id)

def decode : Machine A S → Cursor A S
  | ready xs s => (xs,s)
  | loaded x xs s => (x::xs,s)

def debt : Machine A S → Nat
  | ready .. => 1
  | loaded .. => 0

theorem split_ok : BoundedRefinement (split step) (body step) decode debt 2 := by
  apply BoundedRefinement.of_step
  intro t
  cases t with
  | ready xs s =>
    cases xs with
    | nil => exact ⟨1,le_rfl,rfl,by simp [split,physical,denote]⟩
    | cons x xs =>
      refine ⟨0,by decide,rfl,?_⟩
      simp [split,physical,denote,debt]
  | loaded x xs s =>
    refine ⟨1,le_rfl,rfl,?_⟩
    simp [split,physical,denote,debt]

def Ahead (t s : Cursor A S) (p : Nat) : Prop :=
  ∃ xs, t.1 = xs ++ s.1 ∧ s.2 = xs.foldl step t.2 ∧ p = xs.length

theorem advance : RelRefinement (body step) (body step) (Ahead step) 1 := by
  apply RelRefinement.of_step
  rintro ⟨ts,c⟩ ⟨ss,d⟩ p ⟨xs,h,e,rfl⟩
  dsimp only at h e
  subst ts d
  cases xs with
  | nil =>
    refine ⟨1,le_rfl,?_⟩
    cases ss with
    | nil => exact Eq.refl c
    | cons x ys => exact ⟨0, ⟨[],rfl,rfl,rfl⟩,by simp⟩
  | cons x xs =>
    exact ⟨0,by decide,xs.length,⟨xs,rfl,rfl,rfl⟩,by simp [Nat.add_comm]⟩

abbrev Combined := Via (BoundedRefinement.Graph decode debt) (Ahead step) 2

theorem sessions (t : Machine A S) (s : Cursor A S) (p : Nat)
    (h : Ahead step (decode t) s p) (ns : List Nat) :
    ∃ ms js, History (split step) (body step) (BoundedRefinement.Graph decode debt)
        2 t (decode t) (debt t) ns ms ∧
      History (body step) (body step) (Ahead step) 1 (decode t) s p ms js ∧
      History (split step) (body step) (Combined step) 2 t s (debt t + 2*p) ns js := by
  obtain ⟨ms,outer⟩ := (BoundedRefinement.graph_iff.mp (split_ok step)).sessions
    (t := t) (s := decode t) (p := debt t) ⟨rfl,rfl⟩ ns
  obtain ⟨js,inner⟩ := (advance step).sessions h ms
  exact ⟨ms,js,outer,inner,outer.comp inner⟩

theorem split_delivers (t : Machine A S) :
    run (split step) (debt t + 2*((decode t).1.length + 1)) (.inr t) =
      .inl (finish step (decode t)) :=
  (split_ok step).deadline (by decide) t _ _ (delivers step _ _)

theorem pause (t : Machine A S) (ns : List Nat) :
    Accounts (body step) decode debt 2 t ns.sum
      (ns.foldl (fun z n => run (split step) n z) (.inr t)) :=
  (split_ok step).sessions t ns

open SelectedFixedPoint

theorem meaning (t : Machine A S) (s : S) :
    s ∈ solution (operator (denote (split step))) t ↔ s = finish step (decode t) := by
  have h := (adequate (split step) t _).mpr ⟨_,split_delivers step t⟩
  exact ⟨fun p => Part.mem_unique p h,fun e => e.symm ▸ h⟩

theorem normal (t : Cursor A S) :
    Sum.elim id (finish step) (next step t) = finish step t := by
  obtain ⟨_|⟨a,xs⟩,s⟩ := t <;> rfl

theorem agreed (t s : Cursor A S) (n : Nat) (h : Ahead step t s n) :
    finish step t = finish step s := by
  obtain ⟨xs,e,k,_⟩ := h
  simp only [finish,e,k,List.foldl_append]

open SquareKit.GuardedStreams

def trace (t : Machine A S) : Clock (S ⊕ Machine A S) :=
  ⟨.inr t,run (split step) 1⟩

theorem snapshot (t : Machine A S) (n : Nat) :
    solve (trace step t).eqn (trace step t).seed n = run (split step) n (.inr t) := by
  have h := (trace step t).at_tick n
  rw [Clock.advance_correct] at h
  exact (Sum.inl.inj h).symm.trans (by simp [trace,run])

end DeferredFold
