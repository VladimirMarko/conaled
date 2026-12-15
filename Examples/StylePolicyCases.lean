import Examples.StylePolicy
import Examples.StyleFlushCases

/-! Interrupt only the extra selector operation. Distinguish old
and fresh interpretations across an interrupted switch. -/
namespace StyleRepair.Publication.Restart.Maintenance
open Durability Durability.Publication Journal Handoff Suffix
open Evolution RetryChoice

def origin : Root := ⟨boot,false⟩

def requests (xs : List Action) : List Request := xs.map (fun a => ⟨a,true⟩)

def oldOffer (c : Cut) : Action := .offer (Handoff.request c)
def retryOld : Request := ⟨oldOffer .complete,true⟩

def arrived := (dispatch 8 .second origin ⟨oldOffer .beforeAck,true⟩).root
def armed := (dispatch 8 .second arrived retryOld).root
def failed := dispatch 8 .second armed {retryOld with ok := false}
def selected := dispatch 8 .second failed.root retryOld

private theorem retained (p : Nat) (r : Rule) (xs : List Request) :
    let u := run p r origin xs
    let t := Handoff.run spec (.first [saved prior]) (xs.map Request.action)
    u.1 = t.1.map some ∧ ∀ k, read u.2.image k = some (inspectFull t.2 k) :=
  Maintenance.correct p r (valid_rebuild (initial_holds _)) (.first [saved prior]) xs

private theorem cold_disk (j : Root) (s : Owner) (h : Valid j.image s)
    (a : Request) (xs ys : List Request) :
    let b := (dispatch 8 .second j a).root
    Suffix.replay j.image.disk (xs.map Request.action) =
        some ((Handoff.run step s (xs.map Request.action)).1,(run 8 .fixed j xs).2.image.disk) ∧
    Suffix.replay b.image.disk (ys.map Request.action) =
        some ((Handoff.run step (step s a.action).2 (ys.map Request.action)).1,
          (run 8 .second b ys).2.image.disk) :=
  ⟨replay_eq _ _ h xs,replay_eq _ _ (dispatch_eq 8 .second h a).2 ys⟩

private theorem interrupted :
    armed.seen = true ∧ failed.attempted = .merge ∧ failed.root.seen = true ∧
    selected.attempted = .merge ∧ selected.root.seen = false ∧
    (dispatch 8 .second selected.root retryOld).tested = 0 ∧
    (dispatch 8 .second failed.root retryOld).tested = 1 ∧
    failed.reply = some (.decision (.submitted .replayed)) ∧
    selected.reply = failed.reply := by decide

private theorem forgotten (n : Nat) :
    (run 8 .volatile arrived (List.replicate n retryOld)).2 = arrived :=
  congrArg Prod.snd (repeated 8 .volatile (j := arrived) retryOld rfl n)

private theorem short_or_long :
    optimum 30 0 31 = 0 ∧ optimum 30 127 31 = 158 ∧
    defer 30 127 = 3937 ∧ buy 30 127 31 1 = 188 := by decide

private theorem threshold_choice :
    (∀ delay ≤ 127, optimum 30 127 31 ≤ buy 30 127 31 delay) ∧
    buy 30 127 31 0 < defer 30 127 ∧
    optimum 30 0 31 < buy 30 0 31 0 ∧
    optimum 30 127 31 < defer 30 127 ∧
    ∀ delay, 0 < delay → optimum 30 127 31 < buy 30 127 31 delay :=
  ⟨(optimal _ _ _).2.2,(buy_lt _ _ _).mpr (by decide),separation (by decide) (by decide)⟩

def switchedRun := run 8 (.immediate 1) origin (requests Handoff.program)

private theorem evidence :
    switchedRun.1 = Handoff.trace.1.map some ∧
    read switchedRun.2.image newUse.key =
      some (some ([some .readStyle,some (.literal false)],[(0,.oldSpelling)])) ∧
    read switchedRun.2.image fresh.key =
      some (some ([some .readStyle,some (.literal true)],[(0,.oldSpelling)])) :=
  ⟨by decide,by decide,by decide⟩

def phaseTrial : List Request :=
  [⟨oldOffer .beforeAck,true⟩,{retryOld with ok := false},
    ⟨.activate job .beforeCommit,true⟩,⟨.activate job .beforeAck,true⟩,retryOld,
    ⟨.offer ⟨fresh,Remote.offer after,.complete⟩,true⟩,
    ⟨.offer ⟨fresh,Remote.offer after,.complete⟩,true⟩]

private theorem after_activation :
    let j := (run 8 (.immediate 1) origin phaseTrial).2
    (dispatch 8 (.immediate 1) j retryOld).tested = 0 ∧
    read j.image fresh.key =
      some (some ([some .readStyle,some (.literal true)],[(0,.oldSpelling)])) ∧
    (dispatch 8 .second j ⟨.activate job .complete,true⟩).reply = some .already :=
  ⟨by decide,by decide,by decide⟩

private theorem ineligible :
    (dispatch 8 .second armed ⟨.offer ⟨conflict,Remote.offer after,.complete⟩,true⟩).attempted =
      .remember false ∧
    (dispatch 8 .second armed ⟨.offer ⟨newUse,Remote.bothBad,.complete⟩,true⟩).tested = 0 ∧
    (dispatch 8 (.immediate 2) arrived retryOld).attempted = .skip ∧
    (dispatch 8 (.immediate 1) arrived retryOld).attempted = .merge ∧
    choose .volatile true 2 = .skip :=
  ⟨by decide,by decide,by decide,by decide,volatile_eq _ _⟩

def indexed : Request := ⟨.offer ⟨prior,Shared.pack before,.complete⟩,true⟩

private theorem reset :
    let u := dispatch 8 .second armed indexed
    u.reply = some (.decision (.submitted .replayed)) ∧ u.tested = 0 ∧
    u.attempted = .remember false ∧
    (dispatch 8 .second u.root retryOld).attempted = .remember true ∧
    (dispatch 8 .second (dispatch 8 .second armed {indexed with ok := false}).root
      retryOld).attempted = .merge ∧
    (dispatch 8 (.immediate 1) armed indexed).attempted = .skip := by decide

private theorem missing :
    (dispatch 8 (.immediate 1) ⟨drop armed.image.disk,false⟩ retryOld).attempted = .skip ∧
    (dispatch 8 (.immediate 1) ⟨⟨mixedRoot,(rebuild extended).saved⟩,false⟩ retryOld).reply =
      none := by decide

private theorem threshold_crossing (ok : Bool) :
    (dispatch 8 (.immediate 1) arrived ⟨.offer (Handoff.request .complete),ok⟩).attempted =
      .merge := by
  have hit : select arrived.image = some (.first ((Directory.build [prior]).add 8 newUse)) := rfl
  apply (merge_iff _ _ _ _ hit).mpr
  exact ⟨by decide,by decide,by decide⟩

end StyleRepair.Publication.Restart.Maintenance
