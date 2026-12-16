import Applications.Durability.NarrowPool

/-! Private single-slot draft service. Keep an intent until the selected
disk is durable, then keep a reply until the internal consumer clears it. -/

namespace Durability.Narrow

inductive Job (n : Nat) where
  | idle
  | pending (owner : Fin n) (draft : Ticket)
  | intent (owner : Fin n) (reply : Answer) (target : Disk)
  | ready (owner : Fin n) (reply : Answer)
  deriving DecidableEq

structure Service (n : Nat) where
  pool : Pool n
  job : Job n
  deriving DecidableEq

namespace Service
variable {n : Nat}

def submit (s : Service n) : Option (Service n) := do
  let .idle := s.job | none
  let (t,p) ← s.pool.hold
  return ⟨p,.pending s.pool.selected t⟩

def restore (s : Service n) (d : Disk) : Option (Service n) := do
  if let .intent .. := s.job then none else
    return {s with pool := ← s.pool.restore d}

def decideJob (s : Service n) : Service n :=
  match s.job with
  | .pending i t =>
    let a := publish full t s.pool.root .complete
    {s with job := .intent i a.1 a.2}
  | _ => s

def cancel (s : Service n) : Service n :=
  match s.job with
  | .pending i _ => {s with job := .ready i .refused}
  | _ => s

def install (s : Service n) : Service n :=
  match s.job with
  | .intent _ _ d => {s with pool.disk := d}
  | _ => s

def restart (s : Service n) : Service n :=
  match s.job with
  | .intent i a _ => {s.install with job := .ready i a}
  | _ => s

def poll (s : Service n) : Option Answer :=
  match s.job with
  | .ready _ a => some a
  | _ => none

def clear (s : Service n) : Service n :=
  match s.job with
  | .ready i _ => ⟨s.pool.retire i,.idle⟩
  | _ => s

theorem redo (s : Service n) :
    s.install.install = s.install ∧ s.install.restart = s.restart ∧
    s.restart.restart = s.restart := by
  rcases s with ⟨p,_|⟨i,t⟩|⟨i,a,d⟩|⟨i,a⟩⟩ <;> exact ⟨rfl,rfl,rfl⟩

theorem no_restore (s : Service n) (i : Fin n) (a : Answer) (d y : Disk)
    (h : s.job = .intent i a d) : s.restore y = none := by simp [restore,h]

def Pin (p : Pool n) (i : Fin n) := ∀ j : Fin n, p.held[j] = decide (j = i)

def Free (p : Pool n) := ∀ j : Fin n, p.held[j] = false

def Safe (s : Service n) :=
  match s.job with
  | .idle => Free s.pool
  | .pending i t =>
      Pin s.pool i ∧ ∃ p q : Pool n, p.selected = i ∧ p.hold = some (t,q) ∧ Pool.Live i q s.pool
  | .intent i .. | .ready i .. => Pin s.pool i

variable {s r : Service n}

theorem Safe.submit (h : s.Safe) (ok : s.submit = some r) : r.Safe := by
  rcases s with ⟨p,j⟩
  cases j <;> simp [Service.submit] at ok
  cases hold : p.hold with
  | none => simp [hold] at ok
  | some a =>
      obtain ⟨t,q⟩ := a
      simp [hold] at ok
      subst r
      refine ⟨?_,p,q,rfl,hold,Pool.Live.refl _⟩
      change Free p at h
      unfold Pool.hold at hold
      rw [h] at hold
      cases e : capture p.root with
      | none => simp [e] at hold
      | some a =>
        simp [e] at hold
        obtain ⟨rfl,rfl⟩ := hold
        intro i
        by_cases eq : i = p.selected
        · subst i; simp
        · simpa [Vector.getElem_set,Fin.val_ne_of_ne (Ne.symm eq),eq] using h i

theorem Safe.restore (h : s.Safe) {d : Disk} (ok : s.restore d = some r) : r.Safe := by
  rcases s with ⟨p,j⟩
  cases j <;> simp [Service.restore] at ok
  all_goals cases g : p.restore d <;> simp [g] at ok
  all_goals subst r
  all_goals have same := (Pool.vacant g).1
  · simp only [Safe,Free,same] at h ⊢; exact h
  · obtain ⟨pin,b,q,e,a,l⟩ := h
    exact ⟨by simpa only [Pin,same] using pin,b,q,e,a,l.select g⟩
  · simp only [Safe,Pin,same] at h ⊢; exact h

theorem Safe.clear (h : s.Safe) : s.clear.Safe := by
  rcases s with ⟨p,j⟩
  cases j with
  | ready i a =>
    change Pin p i at h
    change Free (p.retire i)
    intro k
    by_cases eq : k = i
    · subst k; simp [Pool.retire]
    · simpa [Pool.retire,Vector.getElem_set,Fin.val_ne_of_ne (Ne.symm eq),eq] using h k
  | _ => exact h

theorem Safe.phases (h : s.Safe) :
    s.cancel.Safe ∧ s.decideJob.Safe ∧ s.install.Safe ∧ s.restart.Safe := by
  rcases s with ⟨p,j⟩
  cases j with
  | pending i t => exact ⟨h.1,h.1,h,h⟩
  | _ => exact ⟨h,h,h,h⟩

inductive Action
  | hold
  | rollback (d : Disk)
  | decide
  | cancel
  | install
  | restart
  | clear
  | poll
  deriving DecidableEq

def perform (s : Service n) : Action → Service n
  | .hold => s.submit.getD s
  | .rollback d => (s.restore d).getD s
  | .decide => s.decideJob
  | .cancel => s.cancel
  | .install => s.install
  | .restart => s.restart
  | .clear => s.clear
  | .poll => s

theorem Safe.perform (h : s.Safe) (a : Action) : (s.perform a).Safe := by
  obtain ⟨c,d,i,g⟩ := h.phases
  cases a with
  | hold =>
    rw [Service.perform]
    cases e : s.submit with
    | none => exact h
    | some _ => exact h.submit e
  | rollback y =>
    rw [Service.perform]
    cases e : s.restore y with
    | none => exact h
    | some _ => exact h.restore e
  | decide => exact d
  | cancel => exact c
  | install => exact i
  | restart => exact g
  | clear => exact h.clear
  | poll => exact h

theorem Safe.history (h : s.Safe) (xs : List Action) :
    (xs.foldl Service.perform s).Safe := by
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih => exact ih (h.perform x)

theorem drained (h : s.Safe) :
    s.cancel.restart.clear.job = .idle ∧ Free s.cancel.restart.clear.pool := by
  have safe := h.phases.1.phases.2.2.2.clear
  have idle : s.cancel.restart.clear.job = .idle := by
    rcases s with ⟨p,j⟩
    cases j <;> rfl
  exact ⟨idle,by simpa only [Safe,idle] using safe⟩

theorem progress (h : s.Safe) (d : Disk) :
    ∃ r, s.cancel.restart.clear.restore d = some r := by
  obtain ⟨idle,free⟩ := drained h
  have ok : ∃ p, s.cancel.restart.clear.pool.restore d = some p := by
    apply Option.ne_none_iff_exists'.mp
    intro no
    have := (Pool.blocked _ _).mp no s.pool.selected
    simp [free _] at this
  obtain ⟨p,g⟩ := ok
  simp [restore,idle,g]

theorem restore_rejects (h : s.Safe) {i : Fin n} {t : Ticket} (j : s.job = .pending i t)
    {d : Disk} (cut : s.restore d = some r) :
    r.decideJob.restart.poll = some .stale ∧ r.decideJob.restart.pool.disk = d := by
  rw [Safe,j] at h
  obtain ⟨_,p,q,rfl,held,live⟩ := h
  simp only [restore,j] at cut
  cases g : s.pool.restore d with
  | none => simp [g] at cut
  | some u =>
    simp [g] at cut
    subst r
    have stale := (Pool.fenced held live g (.refl _) .complete).1
    simp [decideJob,stale,restart,install,poll,(Pool.vacant g).2.1]

theorem frozen {i : Fin n} {a : Answer} {d : Disk} (j : s.job = .intent i a d)
    (xs : List Action) (h : .restart ∉ xs) :
    (xs.foldl perform s).restart = s.restart := by
  induction xs generalizing s with
  | nil => rfl
  | cons u xs ih =>
    simp at h
    have repeatable : (s.perform u).job = .intent i a d ∧ (s.perform u).restart = s.restart := by
      cases u <;> simp [perform,j,submit,restore,cancel,decideJob,clear,install,restart] at *
    exact (ih repeatable.1 h.2).trans repeatable.2

theorem holding (s : Service n) (h : ∀ i : Fin n, s.pool.held[i] = true) (d : Disk)
    (k : Nat) : (List.replicate k (Action.rollback d)).foldl perform s = s := by
  have closed := (Pool.blocked s.pool d).mpr h
  have stop : s.restore d = none := by
    unfold restore
    cases s.job <;> simp [closed]
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,perform,stop,ih]

private theorem quiet {job : Job n} (j : s.job = job) (xs : List Action)
    (stay : ∀ y : Service n, y.job = job → ∀ a ∈ xs, (y.perform a).job = job) :
    (xs.foldl perform s).job = job := by
  induction xs generalizing s with
  | nil => exact j
  | cons a xs ih =>
    exact ih (stay _ j a List.mem_cons_self)
      (fun y k u m => stay y k u (List.mem_cons_of_mem _ m))

theorem inactive (idle : s.job = .idle) (xs : List Action) (h : .hold ∉ xs) :
    (xs.foldl perform s).job = .idle := by
  apply quiet idle
  intro y j a m
  have ne : a ≠ .hold := by rintro rfl; contradiction
  cases a <;> simp [perform,j,decideJob,cancel,install,restart,clear] at ne ⊢
  rename_i d
  cases e : y.pool.restore d <;> simp [restore,j,e]

/-- The internal consumer may read a receipt again, even if the selected
journal has since changed. A clear ends this guarantee. -/
theorem receipt {i : Fin n} {a : Answer} (ready : s.job = .ready i a)
    (xs : List Action) (h : .clear ∉ xs) :
    (xs.foldl perform s).poll = some a := by
  have same : (xs.foldl perform s).job = .ready i a := by
    apply quiet ready
    intro y j u m
    have ne : u ≠ .clear := by rintro rfl; contradiction
    cases u <;> simp [perform,j,submit,decideJob,cancel,install,restart] at ne ⊢
    rename_i d
    cases e : y.pool.restore d <;> simp [restore,j,e]
  simp [poll,same]

/-- Finish the recorded publication after any interrupted installation.
The durable reply survives until clear, even across later rollbacks.
Command replay starts at completion, before those later actions. -/
theorem retry (h : s.Safe) {i : Fin n} {t : Ticket} (j : s.job = .pending i t)
    {x : State} (now : recover s.pool.disk = some x) (cs : List Cmd)
    (cuts later : List Action) (waits : .restart ∉ cuts) (kept : .clear ∉ later) :
    ∃ p : Pool n, capture p.root = some t ∧
      let z := (cuts.foldl perform s.decideJob).restart
      let u := outcome p.root s.pool.root x .complete
      let v := replies u.2 cs
      (later.foldl perform z).poll = some u.1 ∧ recover z.pool.disk = some u.2 ∧
      ∃ d, replay z.pool.disk cs = some (v.1,d) ∧ recover d = some v.2 ∧
        ∀ k, (recover d).bind (fun y => inspect y k) = inspect v.2 k := by
  rw [Safe,j] at h
  obtain ⟨_,p,q,_,held,_⟩ := h
  obtain ⟨a,b,c⟩ := Pool.after_hold held now .complete cs
  refine ⟨p,(Pool.held_after held).1,?_⟩
  have intent : s.decideJob.job = .intent i
      (publish full t s.pool.root .complete).1 (publish full t s.pool.root .complete).2 :=
    by simp [decideJob,j]
  dsimp only
  rw [frozen intent cuts waits]
  refine ⟨receipt (i := i) ?_ later kept,?_⟩
  · simp only [restart,intent,a]
  · simp only [restart,install,decideJob,j]
    exact ⟨b,c⟩

end Service
end Durability.Narrow
