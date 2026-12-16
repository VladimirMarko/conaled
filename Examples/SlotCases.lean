import Applications.Durability.NarrowSlot
import Examples.ServiceCases

/-! Erasure works up to the first hidden reservation. -/

namespace Durability.Narrow.Ownership

private theorem start : pairStart.Safe := by
  change ∀ i : Fin 2, pairStart.pool.held[i] = false
  decide

private theorem all_histories (xs : List Service.Action) (d : Disk) :
    let y := xs.foldl Slot.perform pairStart.erase
    let z := xs.foldl Service.perform pairStart
    y = z.erase ∧ y.submit = z.submit.map Service.erase ∧
    y.restore d = (z.restore d).map Service.erase ∧ y.poll = z.poll := by
  intro y z
  have eq : y = z.erase := Slot.history start xs
  rw [eq]
  have ok : z.Safe := start.history xs
  exact ⟨rfl,Slot.submit_eq ok,Slot.restore_eq ok d,Slot.poll_eq _⟩

private theorem snapshots (xs ys : List Service.Action)
    (h : xs.foldl Slot.perform pairStart.erase = ys.foldl Slot.perform pairStart.erase) :
    xs.foldl Service.perform pairStart = ys.foldl Service.perform pairStart := by
  rw [Slot.history start,Slot.history start] at h
  exact Slot.faithful (start.history _) (start.history _) h

private theorem reboot :
    let x := single.erase
    let y := x.perform .hold
    let w := y.perform .decide
    let z := (w.perform .install).perform .restart
    y.restore right.disk = none ∧ y.submit = none ∧ w.restore left.disk = none ∧
    z = w.perform .restart ∧ z.poll = some .switched ∧
    z.restore left.disk = none ∧ (z.perform .clear).restore left.disk = some x ∧
    (z.perform .clear).submit = none ∧ x.submit = some y := by
  decide +kernel

private theorem larger :
    let x : Slot 50000 := ⟨49999,left.disk,.ready 0 .stale⟩
    let y := x.perform .clear
    x.restore right.disk = some ⟨1,right.disk,.ready 0 .stale⟩ ∧
      y.restore right.disk = some ⟨0,right.disk,.idle⟩ := by
  decide +kernel

/-- A second producer takes owner 1 while the first job still holds 0. -/
def concurrent : Service 2 := ⟨busy,.pending 0 oldDraft⟩

private theorem hidden :
    rolled.pool.hold = some (newDraft,busy) ∧ rolled.erase = concurrent.erase ∧
    concurrent.restore left.disk = none ∧
    rolled.erase.restore left.disk = some rolled.erase ∧
    rolled.restore left.disk = some rolled := by
  decide +kernel

def answers : List Bool :=
  [oneJob.erase.submit.isNone,oneJob.erase.restore left.disk |>.isNone,
    (writing.erase.perform .restart).poll == some .switched,
    (savedResult.erase.perform .clear).submit.isNone,
    queued.erase.restore left.disk == some rolled.erase,
    concurrent.erase == rolled.erase,
    (concurrent.restore left.disk).isNone,(concurrent.erase.restore left.disk).isSome]

end Durability.Narrow.Ownership
