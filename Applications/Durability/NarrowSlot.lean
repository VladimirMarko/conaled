import Applications.Durability.NarrowService

/-! Derive all reservations and the first vacant name from the only job. -/
namespace Durability.Narrow
variable {n : Nat}

def Job.owner? : Job n → Option (Fin n)
  | .idle => none
  | .pending i _ | .intent i .. | .ready i _ => some i

structure Slot (n : Nat) where
  selected : Fin n
  disk : Disk
  job : Job n
  deriving DecidableEq

def Service.erase (s : Service n) : Slot n := ⟨s.pool.selected,s.pool.disk,s.job⟩

theorem Service.Safe.bits {s : Service n} (h : s.Safe) (i : Fin n) :
    s.pool.held[i] = decide (s.job.owner? = some i) := by
  rcases s with ⟨p,j⟩
  cases j with
  | idle => exact h i
  | pending k t => simpa [Job.owner?,eq_comm] using h.1 i
  | intent k a d | ready k _ => simpa [Job.owner?,eq_comm] using h i

namespace Slot
def vacant : {n : Nat} → Option (Fin n) → Option (Fin n)
  | 0, _ => none
  | 1, i => if i = some 0 then none else some 0
  | _+2, i => if i = some 0 then some 1 else some 0

theorem first (i : Option (Fin n)) :
    (List.finRange n).find? (fun j => !(decide (i = some j))) = vacant i := by
  match n with
  | 0 => rfl
  | 1 => simp [List.finRange_succ,vacant]
  | k+2 =>
    rw [List.finRange_succ,List.finRange_succ]
    by_cases h : i = some 0
    · simp [h,vacant,List.find?,Fin.ext_iff]
    · simp [h,vacant,List.find?]

def submit (x : Slot n) : Option (Slot n) := do
  let .idle := x.job | none
  return {x with job := .pending x.selected (← capture ⟨x.selected.val,x.disk⟩)}

def restore (x : Slot n) (d : Disk) : Option (Slot n) := do
  if let .intent .. := x.job then none else
    return ⟨← vacant x.job.owner?,d,x.job⟩

def poll (x : Slot n) : Option Answer :=
  match x.job with
  | .ready _ a => some a
  | _ => none

def perform (x : Slot n) : Service.Action → Slot n
  | .hold => x.submit.getD x
  | .rollback d => (x.restore d).getD x
  | .poll => x
  | .decide =>
    match x.job with
    | .pending i t =>
      let a := publish full t ⟨x.selected.val,x.disk⟩ .complete
      {x with job := .intent i a.1 a.2}
    | _ => x
  | .cancel =>
    match x.job with
    | .pending i _ => {x with job := .ready i .refused}
    | _ => x
  | .install =>
    match x.job with
    | .intent _ _ d => {x with disk := d}
    | _ => x
  | .restart =>
    match x.job with
    | .intent i a d => ⟨x.selected,d,.ready i a⟩
    | _ => x
  | .clear =>
    match x.job with
    | .ready .. => {x with job := .idle}
    | _ => x

variable {s : Service n}

theorem submit_eq (h : s.Safe) :
    s.erase.submit = s.submit.map Service.erase := by
  have bit := h.bits s.pool.selected
  rcases s with ⟨p,j⟩
  cases j <;> simp [Service.erase,submit,Service.submit,Pool.hold,Pool.root] at *
  simp [bit,Job.owner?]
  cases capture ⟨p.selected.val,p.disk⟩ <;> rfl

theorem restore_eq (h : s.Safe) (d : Disk) :
    s.erase.restore d = (s.restore d).map Service.erase := by
  have fn : (fun i : Fin n => !s.pool.held[i]) =
      (fun i : Fin n => !(decide (s.job.owner? = some i))) := by
    funext i
    rw [h.bits]
  unfold restore Service.restore
  simp only [Service.erase,Pool.restore,fn,first]
  generalize vacant s.job.owner? = i
  cases s.job <;> cases i <;> rfl

theorem poll_eq (s : Service n) : s.erase.poll = s.poll := by
  rcases s with ⟨p,j⟩
  cases j <;> rfl

theorem step (h : s.Safe) (a : Service.Action) :
    s.erase.perform a = (s.perform a).erase := by
  cases a with
  | hold =>
    rw [perform,Service.perform,submit_eq h]
    cases s.submit <;> rfl
  | rollback d =>
    rw [perform,Service.perform,restore_eq h]
    cases s.restore d <;> rfl
  | _ =>
    rcases s with ⟨p,j⟩
    cases j <;> rfl

theorem history (h : s.Safe) (xs : List Service.Action) :
    xs.foldl perform s.erase = (xs.foldl Service.perform s).erase := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [List.foldl_cons,List.foldl_cons,step h,ih (h.perform a)]

theorem faithful {z : Service n} (h : s.Safe) (k : z.Safe) (eq : s.erase = z.erase) :
    s = z := by
  rcases s with ⟨⟨i,d,v⟩,j⟩
  rcases z with ⟨⟨l,f,w⟩,a⟩
  obtain ⟨rfl,rfl,rfl⟩ := Slot.mk.inj eq
  have : v = w := by
    ext m lt
    exact (h.bits ⟨m,lt⟩).trans (k.bits ⟨m,lt⟩).symm
  rw [this]
end Slot
end Durability.Narrow
