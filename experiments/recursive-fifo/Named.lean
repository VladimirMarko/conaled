import QueueInput
import Forms

namespace Named
open QueueInput Forms PartialLoop SelectedFixedPoint

def reference (p : Policy) : Loop Raw Int where
  stop s := s.1.head?.isNone
  give := Prod.snd
  recur s := match s.1 with
    | [] => s
    | x :: xs => match p x with
      | none => (xs, s.2 + x)
      | some y => (xs ++ [y], s.2 + x)

def machine (p : Policy) : Loop Packed Int where
  stop s := (peek s.1).isNone
  give := Prod.snd
  recur s := match peek s.1 with
    | none => s
    | some x => match p x with
      | none => (pop s.1, s.2)
      | some y => (push (pop s.1) y, s.2 + y)

def plain (p : Policy) : Body Raw Int Raw := (reference p).body
def packed (p : Policy) : Body Packed Int Packed := (machine p).body

theorem sessions (p : Policy) (ns : List Nat) (s : Packed) :
    ns.foldl (fun z n => run (plain p) n z) (.inr (decode s)) =
      Sum.map id decode (run (packed p) ns.sum (.inr s)) := by
  apply Loop.move (machine p) (reference p) decode
  · intro t
    simp [machine, reference, decode, peek_view]
  · rintro ⟨q,c⟩ h
    cases hv : view q <;> simp [machine, reference, decode, peek_view, hv] at h ⊢
  · rintro ⟨q,c⟩ h
    cases hv : view q with
    | nil => simp [machine, peek_view, hv] at h
    | cons x xs =>
      cases hp : p x <;>
        simp [machine, reference, decode, peek_view, view_push, view_pop, hv, hp,
          List.sum_append] <;> omega

theorem budget (p : Policy) (n : Nat) (s : Packed) :
    run (plain p) n (.inr (decode s)) =
      Sum.map id decode (run (packed p) n (.inr s)) := by
  simpa using sessions p [n] s

theorem meanings (p : Policy) (s : Packed) (a : Int) :
    a ∈ solution (operator (denote (plain p))) (decode s) ↔
      a ∈ solution (operator (denote (packed p))) s := by
  rw [adequate, adequate]
  apply exists_congr
  intro n
  rw [budget]
  cases run (packed p) n (.inr s) <;> simp

theorem decode_start (xs : List Int) (a : Int) : decode (start xs a) = (xs,a) := by
  simp [decode, start, view_make]

example : Sum.map id decode (run (packed special) 1 (.inr (start [2,5] 0))) =
    .inr ([5,3],2) := by
  rw [← budget, decode_start]
  rfl

example :
    [1,0,2,1].foldl (fun z n => run (plain special) n z) (.inr ([2,5],0)) = .inl 10 ∧
    run (packed special) 4 (.inr (start [2,5] 0)) = .inl 10 := by
  have h := sessions special [1,0,2,1] (start [2,5] 0)
  rw [decode_start] at h
  refine ⟨rfl, ?_⟩
  change Sum.inl (10 : Int) = Sum.map id decode
    (run (packed special) 4 (.inr (start [2,5] 0))) at h
  cases he : run (packed special) 4 (.inr (start [2,5] 0)) <;> simp_all

def missingCredit (p : Policy) : Loop Packed Int :=
  { machine p with recur := fun s => (((machine p).recur s).1, s.2) }

example : let s := start [2,5] 0
    denote (plain special) (decode s) ≠
      Sum.map id decode (denote (missingCredit special).body s) := by
  decide

theorem suspended (n : Nat) :
    run (plain (fun x => some x)) n (.inr ([0],0)) = .inr ([0],0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tick]; exact ih

theorem no_delivery (a : Int) :
    a ∉ solution (operator (denote (packed (fun x => some x)))) (start [0] 0) := by
  rw [← meanings, decode_start, adequate]
  simp [suspended]

end Named
