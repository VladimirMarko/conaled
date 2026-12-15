import Examples.StyleWarmWork
import Examples.StyleAppendCases

namespace StyleRepair.Publication.Warm
open Durability Durability.Publication Journal Handoff Suffix Evolution

def boot := Warm.start Suffix.start

example (m : Mode) (xs : List Action) :
    let u := runAll m boot xs
    let t := Handoff.run spec (.first [saved prior]) xs
    u.1 = t.1.map some ∧ ∀ k, Warm.read m u.2 k = some (inspectFull t.2 k) :=
  Warm.correct (d := boot) (s := .first [prior]) ⟨initial_holds _,trivial⟩ (.first [saved prior]) m xs

def finishRun (m : Mode) := runAll m boot program

example : (finishRun .linear).1 = Handoff.trace.1.map some ∧
    (finishRun .indexed).1 = Handoff.trace.1.map some :=
  ⟨by decide,by decide⟩

example : Warm.read .indexed (finishRun .indexed).2 newUse.key =
      some (some ([some .readStyle,some (.literal false)],[(0,.oldSpelling)])) ∧
    Warm.read .indexed (finishRun .indexed).2 fresh.key =
      some (some ([some .readStyle,some (.literal true)],[(0,.oldSpelling)])) :=
  ⟨by decide,by decide⟩

example (m : Mode) (a : Action) :
    Warm.send m (Warm.start mixedRoot) a = (none,Warm.start mixedRoot) :=
  failed m _ (by decide) a

private def lost := (Warm.send .indexed boot (offerOld .beforeAck)).2
private def halted := (Warm.send .indexed lost (activate .beforeCommit)).2
private def active := (Warm.send .indexed halted (activate .beforeAck)).2

example : lost.cache.isNone ∧ halted.cache.isNone ∧ active.cache.isNone ∧
    Suffix.boundary lost.disk = Suffix.boundary old ∧
    Suffix.boundary halted.disk = Suffix.boundary stopped ∧
    Suffix.boundary active.disk = Suffix.boundary switched ∧
    (Warm.send .indexed active (offerOld .complete)).1 = some (.decision (.submitted .replayed)) :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

-- Equal counts do not license transplanting an old cache.
private def stale := Warm.load .indexed (.first captures)
private def poisoned : Session := ⟨switched,some stale⟩

example : old.pages.count = switched.pages.count ∧
    (Warm.send .indexed poisoned (activate .complete)).1 = some .switched ∧
    (Warm.send .indexed active (activate .complete)).1 = some .already :=
  ⟨by decide,by decide,by decide⟩

-- Preparation requires the ordered prefix, even on an unchanged job.
example : (dispatch old (one stale prior.key) (.activate job) .complete).2.pages.count = 1 ∧
    (dispatch old (full stale) (.activate job) .complete).2.pages.count = 2 :=
  ⟨by decide,by decide⟩

def summary (m : Mode) (xs : List Action) :=
  let (w,r,t) := measure m boot {} xs
  (w.coldScans,w.coldKeys,w.scans,w.listKeys,w.visits,w.localKeys,w.spine,w.builds,
    w.updates,w.packetRows,w.bindings,r,t)

def both (xs : List Action) := (summary .linear xs,summary .indexed xs)

def repeatKey (i : Nat) (c : Cut) : List Action :=
  commands 32 ++ List.replicate 32 (.offer ⟨⟨9,i,after⟩,Remote.offer after,c⟩)

def interruptions (n : Nat) : List Action :=
  (List.range n).map fun i => .offer ⟨⟨8,i,after⟩,Remote.oldPacket,.beforeAck⟩

example : measure .linear boot {} (commands 1) = (⟨5,5,3,3,0,0,5,0,0,4,4⟩,3,0) ∧
    measure .indexed boot {} (commands 1) = (⟨5,5,3,0,7,0,7,19,14,4,4⟩,3,13) :=
  ⟨by decide,by decide⟩

end StyleRepair.Publication.Warm
