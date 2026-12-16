import Applications.Progress.SequencePipeline

set_option autoImplicit false
set_option warningAsError true

namespace Progress.Sequence
open SquareKit PartialSpine Pipeline

inductive Port : Type → Type
  | left : Port Nat
  | right : Port Nat

def selects (p q : Nat) : Pipeline Port (Nat × Nat) :=
  combine (keep (fun x => x % p == 0) (.leaf Port.left))
    (keep (fun y => y % q == 0) (.leaf Port.right))

def gap : Pipeline Port Nat :=
  send (fun z => z.2 - z.1) (selects 2 3)

def shifted : ∀ i, Port i → Pipeline Port i
  | _, .left => .leaf .left
  | _, .right => send Nat.succ (.leaf .right)

def usePorts (l r : Source Nat) : ∀ i, Port i → Source i
  | _, .left => l
  | _, .right => r

theorem pairs (l r : Source Nat) (p q : Nat) :
    decode ((selects p q).fold machine (usePorts l r)) =
      Observations.zipLeft (Observations.filter (fun x => some (x % p == 0)) (decode l))
        (Observations.filter (fun y => some (y % q == 0)) (decode r)) :=
  commute (usePorts l r) (fun _ port => decode (usePorts l r _ port)) (fun _ _ => rfl) (selects p q)

theorem shifted_gap (l r : Source Nat) :
    decode ((gap.bind shifted).fold machine (usePorts l r)) =
      Observations.map (fun z => z.2 - z.1)
        (Observations.zipLeft (Observations.filter (fun x => some (x % 2 == 0)) (decode l))
          (Observations.filter (fun y => some (y % 3 == 0)) (Observations.map Nat.succ (decode r)))) :=
  substitute (usePorts l r) (fun _ port => decode (usePorts l r _ port))
    (fun _ _ => rfl) shifted gap

end Progress.Sequence

namespace Progress.Sequence
open SquareKit PartialSpine
namespace Trials

def endNow : Step Unit Nat := fun _ => .inl none

def spin : Step Unit Nat := fun _ => .inr ()

def waitOne : Step Bool Nat
  | false => .inr true
  | true => .inl (some (7,true))

theorem empty (n : Nat) :
    (observe spin n ()).view.1 = (observe endNow n ()).view.1 := by
  have stuck : observe spin n () = .bottom := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  rw [stuck]
  cases n <;> rfl

theorem distinguishes_end : meaning spin () ≠ meaning endNow () := by
  intro eq
  have mem : PartialSpine.nil ∈ meaning spin () := eq.symm ▸
    (show PartialSpine.nil ∈ meaning endNow () from ⟨1,le_rfl⟩)
  obtain ⟨n,h⟩ := mem
  induction n with
  | zero => cases h
  | succ n ih => exact ih h

theorem demand :
    observe (pair spin endNow) 1 ⟨(),(),none⟩ = .bottom ∧
    observe (pair endNow spin) 1 ⟨(),(),none⟩ = .nil :=
  ⟨rfl,rfl⟩

theorem delayed :
    meaning waitOne false = meaning waitOne true ∧
    observe waitOne 1 false ≠ observe waitOne 1 true ∧
    observe waitOne 1 false = observe spin 1 () ∧
    observe waitOne 2 false ≠ observe spin 2 () :=
  ⟨silence rfl, (by intro h; cases h), rfl, (by intro h; cases h)⟩

def ticks : Source Nat := ⟨Nat,0,fun i => .inl (some (i,i+1))⟩

def runGap := (gap.bind shifted).fold machine (usePorts ticks ticks)

theorem shifted_output :
    (observe runGap.step 10 runGap.seed).view.1 = [3,4] := by decide

def later := (gap.bind shifted).fold machine (fun i x => delay (usePorts ticks ticks i x))

theorem shifted_same : decode later = decode runGap :=
  cancel id (gap.bind shifted) (usePorts ticks ticks) (fun _ => delay)
    (fun _ _ => delay_decode _)

theorem shifted_cost :
    (observe later.step 10 later.seed).view.1 = [3] ∧
    (observe later.step 11 later.seed).view.1 = [3,4] := by decide

end Trials
end Progress.Sequence
