import Examples.StyleHandoff
import Examples.StyleSwitchCases

namespace StyleRepair.Publication.Handoff
open Durability Durability.Publication Evolution Switch

def job := prepare [prior]
def request (c : Cut) : Exact.Attempt := ⟨newUse,Remote.oldPacket,c⟩
def next : Record Program := ⟨7,3,before⟩
def same : Exact.Attempt := ⟨next,Shared.pack before,.complete⟩

def boundary (c : Cut) := (Exact.runAll Exact.store job.base [request c]).2

def retry (g : Flags) := (step (.last g) (.offer (request .complete))).1

-- The old publisher reports the same interruption in either case.
-- Only one journal still admits the unchanged job.
example : (Exact.runAll Exact.store job.base [request .beforeCommit]).1 =
      (Exact.runAll Exact.store job.base [request .beforeAck]).1 ∧
    boundary .beforeCommit = [prior] ∧ boundary .beforeAck = Evolution.captures ∧
    unchanged job (boundary .beforeCommit) = some job.flags ∧
    unchanged job (boundary .beforeAck) = none := by decide

example : finish job (boundary .beforeAck) = some (Switch.align Evolution.captures) :=
  finish_live job [request .beforeAck]

-- The correct marker locations alone cannot compensate for a stale rank.
example : retry (Switch.align Evolution.captures) = .decision (.submitted .replayed) ∧
    retry (reconstruct (Switch.align Evolution.captures) (rank job.base 1)) =
      .decision (.refused .content) ∧
    retry (Switch.align (boundary .beforeCommit)) = .decision (.refused .content) := by decide

def program : List Action :=
  [.offer (request .beforeAck), .activate job .beforeCommit, .offer same,
   .activate job .beforeAck,
   .offer ⟨fresh,Remote.offer after,.complete⟩,
   .activate job .complete, .offer (request .complete),
   .offer ⟨fresh,Remote.offer after,.complete⟩,
   .offer ⟨fresh,Remote.oldPacket,.complete⟩,
   .offer ⟨newUse,Remote.bothBad,.complete⟩,
   .offer ⟨conflict,Remote.offer after,.complete⟩]

def trace := run step (.first [prior]) program

example : trace.1 = (run spec (.first [saved prior]) program).1 ∧
    ∀ k, inspect trace.2 k = inspectFull (run spec (.first [saved prior]) program).2 k :=
  continued [saved prior] program

example : trace.1 =
    [.decision (.submitted .interrupted), .interrupted, .decision (.submitted .published),
     .interrupted, .decision (.submitted .published), .already,
     .decision (.submitted .replayed), .decision (.submitted .replayed),
     .decision (.refused .content), .decision (.refused .metadata),
     .decision (.submitted .conflict)] := by decide

example : inspect trace.2 newUse.key =
      some ([some .readStyle,some (.literal false)],[(0,.oldSpelling)]) ∧
    inspect trace.2 fresh.key =
      some ([some .readStyle,some (.literal true)],[(0,.oldSpelling)]) := by decide

example (xs : List Exact.Attempt) :
    let s := (run step (.first [prior]) (xs.map Action.offer)).2
    (step s (.activate job .beforeCommit)).2 = s ∧
      (step s (.activate job .complete)).1 = .switched :=
  ⟨congrArg Prod.snd (resume job xs).1,congrArg Prod.fst (resume job xs).2.1⟩

example (xs : List Action) :
    let s := (run step (.last (Switch.align Evolution.captures)) xs).2
    step s (.activate (prepare []) .complete) = (.already,s) :=
  retry_active ..

example : finish (prepare Evolution.captures) [prior] = none ∧
    finish (prepare Evolution.captures) [newUse,prior] = none := by decide

-- Same length and same key, but a different program at that key.
def changed := prepare [⟨7,1,before⟩]
def live : Exact.Journal := [newUse]

example : changed.base.map Record.key = live.map Record.key ∧
    (step (.first live) (.activate changed .complete)).1 = .stale ∧
    retry (reconstruct (Switch.align live) (rank changed.base 1)) =
      .decision (.refused .content) ∧
    retry (Switch.align live) = .decision (.submitted .replayed) := by decide

-- Treating the mixed archive as entirely old after restart changes
-- the answer for the new rule's first commitment.
def wrongRestart : Owner :=
  match trace.2 with
  | .first j => .first j
  | .last g => .last (Switch.align (g.map History.request))

example : inspect wrongRestart fresh.key ≠ inspect trace.2 fresh.key := by decide

example : unchanged job [prior,next] = none ∧
    finish job [prior,next] = finish (prepare [prior,next]) [prior,next] ∧
    (measured job [prior,next]).2 = 0 :=
  ⟨by decide, (restart_iff ..).mpr (List.prefix_append [prior] [next]), by decide⟩

def expensive := prepare [⟨8,0,Remote.deep⟩,⟨8,1,Remote.deep⟩]
def suffix : Exact.Journal := [newUse,next]
def costs :=
  ((scan expensive.base).2, (measured expensive (expensive.base ++ suffix)).2,
   (scan (expensive.base ++ suffix)).2, (measured changed live).2)

example : costs = (130,3,133,0) := by decide

example : measured expensive (expensive.base ++ suffix) =
    (some (extend expensive suffix).flags,3) := by
  apply Prod.ext
  · rw [measured_eq]
    exact (finish_iff ..).mpr ⟨List.prefix_append ..,(extend expensive suffix).checked⟩
  · exact (probes expensive suffix).1.trans (by decide)

end StyleRepair.Publication.Handoff
