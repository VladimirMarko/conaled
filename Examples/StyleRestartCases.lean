import Examples.StyleRestartWork
import Examples.StyleWarmCases

namespace StyleRepair.Publication.Restart
open Durability Durability.Publication Journal Handoff Suffix Evolution

def boot := rebuild Suffix.start

private theorem restart_history (n : Nat) (xs : List Action) :
    let u := runAll n boot xs
    let t := Handoff.run spec (.first [saved prior]) xs
    u.1 = t.1.map some ∧ ∀ k, read u.2 k = some (inspectFull t.2 k) :=
  Restart.correct (valid_rebuild (initial_holds _)) (.first [saved prior]) n xs

private def duplicate := ((Directory.build [newUse]).add 2 prior).add 2 conflict

private theorem duplicate_precedence : duplicate.recent = [] ∧ duplicate.find newUse.key = some newUse ∧
    ((Directory.build []).add 8 newUse |>.add 8 conflict).find newUse.key = some newUse :=
  ⟨by decide,by decide,by decide⟩

private def stoppedOffer := (send 8 boot (offerOld .beforeCommit)).2
private def lost := (send 8 boot (offerOld .beforeAck)).2
private def halted := (send 8 lost (activate .beforeCommit)).2
private def active := (send 8 halted (activate .beforeAck)).2

private theorem commit_cuts : (send 8 stoppedOffer (offerOld .complete)).1 = some (.decision (.submitted .published)) ∧
    (send 8 lost (offerOld .complete)).1 = some (.decision (.submitted .replayed)) ∧
    stamp lost.disk = stamp halted.disk ∧ stamp active.disk = stamp switched ∧
    (send 8 active (offerOld .complete)).1 = some (.decision (.submitted .replayed)) :=
  ⟨by decide,by decide,by decide,by decide,by decide⟩

-- Matching counts and phases cannot justify a hit under a different root.
private def stale : Image :=
  ⟨Suffix.again,(rebuild (save Suffix.again.pages (.first [newUse]))).saved⟩

private theorem stale_directory : (select stale).isNone ∧
    (send 1 stale (offerOld .complete)).1 = some (.decision (.submitted .published)) ∧
    (select ⟨mixedRoot,(rebuild extended).saved⟩).isNone ∧
    (send 8 ⟨mixedRoot,(rebuild extended).saved⟩ (offerOld .complete)).1 = none ∧
    (select ⟨switched,lost.saved⟩).isNone :=
  ⟨by decide,by decide,by decide,by decide,by decide⟩

-- Across distinct allocations, every stamp field can coincide.
private def fork := Suffix.initial (.first [newUse])
private def forged : Image := ⟨fork,boot.saved⟩

private theorem same_stamp_fork : stamp fork = stamp Suffix.start ∧ (select forged).isSome ∧
    (send 1 forged (offerOld .complete)).1 = some (.decision (.submitted .published)) ∧
    (send 1 (drop fork) (offerOld .complete)).1 = some (.decision (.submitted .replayed)) :=
  ⟨by decide,by decide,by decide,by decide⟩

private theorem drop_and_rebuild (n : Nat) (xs ys : List Action) :
    let i := (runAll n boot xs).2
    (runAll n (drop i.disk) ys).1 = (runAll n (rebuild i.disk) ys).1 := by
  have g := ((valid_rebuild (initial_holds (.first [prior]))).history n xs).2
  exact (g.drop.history n ys).1.trans ((valid_rebuild g.1).history n ys).1.symm

private def finalImage := (runAll 2 boot program).2

private theorem mixed_handoff : (runAll 1 boot program).1 = Handoff.trace.1.map some ∧
    (runAll 2 boot program).1 = Handoff.trace.1.map some ∧
    read finalImage newUse.key =
      some (some ([some .readStyle,some (.literal false)],[(0,.oldSpelling)])) ∧
    read finalImage fresh.key =
      some (some ([some .readStyle,some (.literal true)],[(0,.oldSpelling)])) :=
  ⟨by decide,by decide,by decide,by decide⟩

def trial (xs : List Action) :=
  let initialCost := buildCost {scans := 1} (.first [prior])
  [measure 1 (drop Suffix.start) {} xs,measure 1 boot initialCost xs,measure 8 boot initialCost xs]

def repeatTail : List Action :=
  Warm.interruptions 31 ++ List.replicate 128
    (.offer ⟨⟨8,30,after⟩,Remote.oldPacket,.beforeAck⟩)

private theorem short_trial : trial (commands 1) =
    [some (⟨5,5,0,0,0,0,0,0⟩,0,7),some (⟨3,0,7,0,19,33,0,0⟩,13,7),
      some (⟨3,0,7,0,5,19,2,0⟩,9,7)] := by decide

end StyleRepair.Publication.Restart
