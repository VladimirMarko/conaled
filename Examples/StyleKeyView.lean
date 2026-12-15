import Applications.Durability.JournalIndex
import Examples.StyleAppend

/-! An ordinary offer can observe only the first record for its key.
Activation can observe the entire ordered prefix. -/
namespace StyleRepair.Publication.Warm
open Durability Durability.Publication Journal Handoff Suffix

abbrev Cache := Phase (Rows Program) (Rows (Program × Bool))

def load (m : Mode) : Owner → Cache
  | .first j => .first (Journal.load m j)
  | .last j => .last (Journal.load m j)

def full : Cache → Owner
  | .first j => .first j.ordered
  | .last j => .last j.ordered

def Good : Cache → Prop
  | .first j => j.Good
  | .last j => j.Good

theorem load_ok (m : Mode) (s : Owner) : Good (load m s) ∧ full (load m s) = s := by
  cases s <;> simp [Good,load,full,Rows.good_load]

def one (v : Cache) (k : Key) : Owner :=
  match v with
  | .first j => .first (j.find k).toList
  | .last j => .last (j.find k).toList

def view (v : Cache) : Bank.Command → Owner
  | .offer q _ => one v q.key
  | .activate _ => full v

variable {v : Cache}

theorem Good.read (h : Good v) (k : Key) : inspect (one v k) k = inspect (full v) k := by
  cases v with
  | first j =>
    change j.Good at h
    simp only [one,full,inspect,Exact.reconstruct,h.restrict k]
  | last j =>
    change j.Good at h
    simp only [one,full,inspect,Evidence.read,h.restrict k]

theorem Good.offer (h : Good v) (q : Record Program) (w : Shared.Packet) :
    let a := Action.offer ⟨q,w,.complete⟩
    (step (one v q.key) a).1 = (step (full v) a).1 := by
  cases v with
  | first j =>
    change j.Good at h
    simp only [one,full,step,Exact.store,Batch.check]
    split_ifs <;> simp only
    simp only [submit,Receipt.strip,h.restrict q.key]
    split <;> rename_i hit <;> simp only [Record.key] at hit ⊢ <;> rw [hit]
  | last j =>
    change j.Good at h
    simp only [one,full,step,Evidence.deliver,h.restrict q.key]
    split_ifs <;> try rfl
    simp only [History.send,h.restrict q.key]
    split <;> rfl

/-- The staged offer writes the submitted capture and is independent
of the private next owner's other rows. -/
theorem Good.dispatch (h : Good v) (d : Disk) (x : Bank.Command) (c : Cut) :
    dispatch d (view v x) x c = dispatch d (full v) x c := by
  cases x with
  | activate => rfl
  | offer q w =>
    simp only [Suffix.dispatch,view,stage,Bank.Command.action,h.offer q w]
    cases c <;> rfl

def extend (v : Cache) (q : Record Program) : Cache :=
  match v with
  | .first j => .first (j.add q)
  | .last j => .last (j.add (History.evaluate (fun _ => false) q))

theorem Good.published (h : Good v) (q : Record Program) (w : Shared.Packet)
    (ok : (step (full v) (.offer ⟨q,w,.complete⟩)).1 = .decision (.submitted .published)) :
    Good (extend v q) ∧ full (extend v q) = (step (full v) (.offer ⟨q,w,.complete⟩)).2 := by
  cases v with
  | first j =>
    change j.Good at h
    simp only [full,step,Exact.store,Batch.check] at ok ⊢
    split_ifs at ok ⊢ <;> simp at ok
    simp only [submit,Receipt.strip] at ok ⊢
    split at ok
    · rename_i old hit
      have eta : (⟨q.session,q.id,q.payload⟩ : Record Program) = q := rfl
      by_cases e : old = q <;> simp [eta,e] at ok
    · rename_i miss
      refine ⟨h.add miss,?_⟩
      simp [extend]
  | last j =>
    change j.Good at h
    simp only [full,step,Evidence.deliver] at ok ⊢
    split_ifs at ok ⊢ <;> simp at ok
    simp only [History.send] at ok ⊢
    split at ok
    · simp [ite_eq_iff] at ok
    · rename_i miss
      refine ⟨h.add miss,?_⟩
      simp [extend]

end StyleRepair.Publication.Warm
