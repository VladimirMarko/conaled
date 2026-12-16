import Applications.Durability.NarrowPool
import Examples.OwnerCases

/-! Two slots, a lost reply and a delayed duplicate across rollback. -/

namespace Durability.Narrow.Ownership
open Publication
def initialPool : Pool 2 := ⟨0,left.disk,#v[false,false]⟩
def firstHeld : Pool 2 := ⟨0,left.disk,#v[true,false]⟩
def returned : Pool 2 := ⟨1,left.disk,#v[true,false]⟩
def busy : Pool 2 := ⟨1,left.disk,#v[true,true]⟩
def oldDraft : Ticket := { token with owner := 0 }
def newDraft : Ticket := { token with owner := 1 }

private theorem both :
    initialPool.hold = some (oldDraft,firstHeld) ∧
    firstHeld.hold = none ∧ firstHeld.restore left.disk = some returned ∧
    returned.hold = some (newDraft,busy) ∧ busy.restore right.disk = none ∧
    (busy.retire 0).restore right.disk = some ⟨0,right.disk,#v[false,true]⟩ := by
  decide +kernel

private theorem rollback :
    let ack := publish full oldDraft firstHeld.root .lost
    let now := {firstHeld with disk := ack.2}
    ack.1 = .lost ∧
    replay now.disk [.change none .complete,replayed,.get 0] =
      some ([(none,.already),(none,.submitted .replayed),(none,.value (some 0))],ack.2) ∧
    now.restore left.disk = some returned ∧
    publish full oldDraft returned.root .complete = (.stale,left.disk) ∧
    runDisk ack.2 (.get 0) = some ((none,.value (some 0)),ack.2) ∧
    (returned.retire 0).restore left.disk = some initialPool ∧
    (publish full oldDraft initialPool.root .complete).1 = .switched := by
  decide +kernel

private theorem delayed :
    publish full oldDraft returned.root .complete = (.stale,left.disk) ∧
    publish quick oldDraft returned.root .complete = (.stale,left.disk) := by
  let ack := publish full oldDraft firstHeld.root .lost
  have past := Pool.Live.update (Pool.Live.refl (i := initialPool.selected) firstHeld) ack.2
  exact Pool.fenced both.1 past rollback.2.2.1 (Pool.Live.refl returned) .complete

private theorem retry (xs : List Cmd) :
    let a := publish full oldDraft firstHeld.root .lost
    let v := replies ⟨true,2,[⟨0,0,0⟩]⟩ xs
    ∃ d, replay a.2 xs = some (v.1,d) ∧ recover d = some v.2 ∧
      ∀ k, (recover d).bind (fun y => inspect y k) = inspect v.2 k :=
  (Pool.after_hold both.1 (z := firstHeld)
    (show recover firstHeld.disk = some ⟨false,1,[⟨0,0,0⟩]⟩ by decide) .lost xs).2.2

private theorem two (f : Fin 3 → Fin 2) (ts : Fin 3 → Ticket)
    (h : ∀ k, capture ⟨(f k).val,left.disk⟩ = some (ts k))
    (gate : Fin 3 → Ticket → Bool) (a : ∀ k, gate k (ts k) = true) :
    ¬ ∀ i j, i < j → gate j (ts i) = false :=
  Pool.exhausted f left.disk ts h gate a

private theorem busy_until_drain (p : Pool 2) (d : Disk)
    (h : ∀ i : Fin 2, p.held[i] = true) (i : Fin 2) :
    p.restore d = none ∧ ∃ q, (p.retire i).restore d = some q :=
  ⟨(Pool.blocked p d).mpr h,Pool.available p d i⟩

private theorem same_again :
    ∃ z, (busy.retire 0).restore left.disk = some z ∧ z.selected = 0 :=
  Pool.only_free (by decide) _

private theorem issuance :
    (∃ q, firstHeld.hold = some (oldDraft,q)) ↔
      firstHeld.held[firstHeld.selected] = false ∧ capture firstHeld.root = some oldDraft :=
  Pool.hold_iff

def outcomes : List Bool :=
  [(firstHeld.hold).isNone, (busy.restore right.disk).isNone,
    (busy.retire 0 |>.restore left.disk).isSome,
    full oldDraft returned.root,full oldDraft initialPool.root]

end Durability.Narrow.Ownership
