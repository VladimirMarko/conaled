import Applications.Durability.NarrowService
import Examples.PoolCases

/-! Restart during publication, block on one name and restore under two. -/

namespace Durability.Narrow.Ownership
open Publication

def single : Service 1 := ⟨⟨0,left.disk,#v[false]⟩,.idle⟩
def oneJob := single.perform .hold
def writing := oneJob.decideJob
def savedResult := writing.restart

private theorem safe : single.Safe := by
  change ∀ i : Fin 1, single.pool.held[i] = false
  decide

private theorem crash (xs : List Service.Action) (no : .restart ∉ xs) :
    (xs.foldl Service.perform writing).restart = savedResult := by
  apply Service.frozen (i := 0) (a := .switched)
    (d := (publish full oldDraft initialPool.root .complete).2) _ xs no
  decide +kernel

private theorem cannot_restore (d : Disk) : writing.restore d = none :=
  Service.no_restore writing 0 .switched (publish full oldDraft initialPool.root .complete).2
    d (by decide +kernel)

private theorem service_reads (cs : List Cmd) (cuts later : List Service.Action)
    (waits : .restart ∉ cuts) (kept : .clear ∉ later) :
    let v := replies ⟨true,2,[⟨0,0,0⟩]⟩ cs
    let z := (cuts.foldl Service.perform writing).restart
    (later.foldl Service.perform z).poll = some .switched ∧
    ∃ d, replay z.pool.disk cs = some (v.1,d) ∧ recover d = some v.2 ∧
      ∀ k, (recover d).bind (fun y => inspect y k) = inspect v.2 k := by
  have good : oneJob.Safe := safe.perform .hold
  obtain ⟨p,g,reply,_,ok⟩ := Service.retry good
    (i := 0) (t := oldDraft) (by decide)
    (show recover oneJob.pool.disk = some ⟨false,1,[⟨0,0,0⟩]⟩ by decide) cs cuts later waits kept
  have same : oneJob.pool.root = p.root :=
    (full_iff g _).mp (by decide)
  rw [← same] at reply ok
  exact ⟨reply,ok⟩

private theorem waits (k : Nat) :
    (List.replicate k (Service.Action.rollback left.disk)).foldl Service.perform oneJob = oneJob :=
  Service.holding _ (by decide) _ _

private theorem resumes (xs : List Service.Action) :
    ∃ r, (xs.foldl Service.perform single).cancel.restart.clear.restore left.disk = some r :=
  Service.progress (safe.history xs) _

def pairStart : Service 2 := ⟨initialPool,.idle⟩
def queued := pairStart.perform .hold
def rolled := queued.perform (.rollback left.disk)

private theorem stale :
    rolled.decideJob.restart.poll = some .stale ∧
    rolled.decideJob.restart.pool.disk = left.disk := by
  have init : pairStart.Safe := by
    change ∀ i : Fin 2, pairStart.pool.held[i] = false
    decide
  exact Service.restore_rejects (s := queued) (init.perform .hold)
    (i := 0) (t := oldDraft) (by decide) (by decide)

private theorem recover_twice :
    writing.install.install = writing.install ∧ writing.install.restart = savedResult ∧
      savedResult.restart = savedResult := Service.redo writing

private theorem held :
    savedResult.poll = some .switched ∧ savedResult.restart.poll = some .switched ∧
    savedResult.clear.poll = none ∧ savedResult.clear.restart.poll = none ∧
    savedResult.clear.restore left.disk = some single ∧
    oneJob.cancel.restart.poll = some .refused ∧
    oneJob.cancel.clear = single ∧
    oneJob.restore left.disk = none ∧ writing.restore left.disk = none ∧
    savedResult.restore left.disk = none := by decide +kernel

private theorem external :
    let reused := savedResult.clear.perform (.rollback left.disk)
    reused = single ∧ reused.job = .idle ∧
      (publish full oldDraft reused.pool.root .complete).1 = .switched ∧
      reused.submit = some oneJob := by decide +kernel

def control : List Bool :=
  [oneJob.submit.isNone, oneJob.restore left.disk |>.isNone,
    writing.install.restart == savedResult, savedResult.poll == some .switched,
    savedResult.clear.restore left.disk == some single, rolled.decideJob.restart.poll == some .stale,
    full oldDraft single.pool.root]

private theorem stays_drained (xs : List Service.Action) (h : .hold ∉ xs) :
    (xs.foldl Service.perform savedResult.clear).job = .idle :=
  Service.inactive (by decide) xs h

private theorem poll_again (xs : List Service.Action) (h : .clear ∉ xs) :
    (xs.foldl Service.perform queued.decideJob.restart).poll = some .switched :=
  Service.receipt (i := 0) (by decide +kernel) xs h

private theorem after_restore :
    let s := queued.decideJob.restart
    let t := s.perform (.rollback left.disk)
    t.pool.selected ≠ s.pool.selected ∧ t.restart.poll = some .switched ∧
      t.clear.restart.poll = none := by decide +kernel

end Durability.Narrow.Ownership
