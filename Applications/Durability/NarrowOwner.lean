import Applications.Durability.NarrowSwitch

/-! Guard a staged conversion with either a full root comparison or
a branch and revision check along the same command history. -/
namespace Durability.Narrow

def Advances (s t : State) := s = t ∨ s.rev < t.rev

theorem Advances.trans {s t u : State} (a : Advances s t) (b : Advances t u) :
    Advances s u := by
  rcases a with rfl|x
  · exact b
  rcases b with rfl|y
  · exact .inr x
  exact .inr (x.trans y)

theorem progress {s : State} (h : Valid s.active s.rows) (c : Cmd) :
    Advances s (step s c).2 := by
  have offerStep (o : Offer) : Advances s (offer s o).2 := by
    rcases (preserves h o).2 with eq|⟨_,rev,_⟩
    · exact .inl eq.symm
    · exact .inr (by rw [rev];omega)
  cases c with
  | get => exact .inl rfl
  | submit o => exact offerStep o
  | change o cut =>
    have first : Advances s (race s o).2 := by
      cases o with
      | none => exact .inl rfl
      | some a => exact offerStep a
    refine first.trans ?_
    simp only [step,installRef]
    split_ifs <;> first | exact .inl rfl | exact .inr (Nat.lt_succ_self _)

theorem replies_progress {s : State} (h : Valid s.active s.rows) (cs : List Cmd) :
    Advances s (replies s cs).2 := by
  induction cs generalizing s with
  | nil => exact .inl rfl
  | cons c cs ih => exact (progress h c).trans (ih (runDisk_eq h c).1)

theorem same_revision {s : State} (h : Valid s.active s.rows) (cs : List Cmd)
    (eq : (replies s cs).2.rev = s.rev) : (replies s cs).2 = s := by
  rcases replies_progress h cs with same|lt
  · exact same.symm
  · omega

open Upgrade

structure Root where
  owner : Nat
  disk : Disk
  deriving DecidableEq

structure Ticket where
  owner : Nat
  rev : Nat
  frame : Frame
  deriving DecidableEq

def capture (r : Root) : Option Ticket :=
  match prepare r.disk with
  | .staged v f => some ⟨r.owner,v,f⟩
  | _ => none

def Ticket.expected (t : Ticket) : Option Root := do
  let s ← recover ⟨true,t.rev,.bytes t.frame⟩
  return ⟨t.owner,⟨false,t.rev,.old s.rows⟩⟩

def full (t : Ticket) (r : Root) := decide (t.expected = some r)

def quick (t : Ticket) (r : Root) :=
  decide (r.owner = t.owner ∧ r.disk.active = false ∧ r.disk.rev = t.rev)

theorem captured {r : Root} {t : Ticket} (h : capture r = some t) :
    t.expected = some r ∧ prepare r.disk = .staged t.rev t.frame := by
  obtain ⟨id,a,v,b⟩ := r
  cases a <;> cases b <;> simp [capture,prepare] at h
  rename_i xs
  cases e : ready xs with
  | none => simp [e] at h
  | some f =>
    simp only [e,Option.some.injEq] at h
    subst t
    simp [Ticket.expected,prepare,e,ready_recovers v e]

theorem full_iff {r : Root} {t : Ticket} (h : capture r = some t) (z : Root) :
    full t z = true ↔ z = r := by simp [full,(captured h).1,eq_comm]

/-- The only evolution allowed while retaining a branch identity. -/
def Later (r z : Root) :=
  r.owner = z.owner → ∃ s cs, recover r.disk = some s ∧ z.disk = encode (replies s cs).2

variable {r z : Root} {t : Ticket}

theorem capture_fields (h : capture r = some t) :
    r.owner = t.owner ∧ r.disk.active = false ∧ r.disk.rev = t.rev := by
  have e := (captured h).1
  unfold Ticket.expected at e
  cases v : recover ⟨true,t.rev,.bytes t.frame⟩ with
  | none => simp [v] at e
  | some s =>
    simp [v] at e
    subst r
    exact ⟨rfl,rfl,rfl⟩

theorem quick_iff (h : capture r = some t) (g : Later r z) : quick t z = true ↔ z = r := by
  rw [quick,decide_eq_true_eq]
  have k := capture_fields h
  refine ⟨fun a => ?_,fun e => e.symm ▸ k⟩
  have equal := k.1.trans a.1.symm
  obtain ⟨s,cs,old,now⟩ := g equal
  obtain ⟨v,eq⟩ := canonical old
  have rev : (replies s cs).2.rev = s.rev := by
    have saved := k.2.2
    rw [eq] at saved
    have live := a.2.2
    rw [now] at live
    exact live.trans saved.symm
  have same := same_revision v cs rev
  have disks := now.trans ((congrArg encode same).trans eq.symm)
  cases z; cases r; exact congrArg₂ Root.mk equal.symm disks

def publish (guard : Ticket → Root → Bool) (t : Ticket) (z : Root) (c : Window) :=
  if guard t z then install (.staged t.rev t.frame) z.disk c else (.stale,z.disk)

theorem publish_eq {check : Ticket → Root → Bool} {s : State}
    (h : capture r = some t) (g : recover z.disk = some s)
    (safe : check t z = true ↔ z = r) (c : Window) :
    Follows (if z = r then installRef s s c else (.stale,s)) (publish check t z c) := by
  obtain ⟨v,eq⟩ := canonical g
  by_cases e : z = r
  · subst z
    have u := (captured h).2
    rw [eq] at u
    simp only [publish,safe,ite_true,eq,← u]
    exact install_spec v none c
  · simp [publish,safe,e,Follows,eq,v]

/-- The allocator supplies the first unused identity, outside the disk.
Forking or restoring consumes one identity even for identical contents. -/
def issue (next : Nat) (d : Disk) : Root × Nat := (⟨next,d⟩,next+1)

theorem revoked (h : capture r = some t) {next : Nat} (old : r.owner < next)
    (d : Disk) (c : Window) :
    let a := issue next d
    a.1.owner < a.2 ∧
    publish quick t a.1 c = (.stale,d) ∧ publish full t a.1 c = (.stale,d) := by
  have ne : (issue next d).1 ≠ r := fun e =>
    old.ne (congrArg Root.owner e).symm
  have g : Later r (issue next d).1 := fun same => (old.ne same).elim
  simp only [publish,quick_iff h g,full_iff h,ne,ite_false]
  exact ⟨Nat.lt_succ_self _,rfl,rfl⟩

def outcome (r z : Root) (s : State) (c : Window) :=
  if z = r then installRef s s c else (.stale,s)

theorem continuation {check : Ticket → Root → Bool} {s : State}
    (h : capture r = some t) (g : recover z.disk = some s)
    (safe : check t z = true ↔ z = r) (c : Window) (cs : List Cmd) :
    let a := publish check t z c
    let u := outcome r z s c
    let v := replies u.2 cs
    a.1 = u.1 ∧ recover a.2 = some u.2 ∧
    ∃ d, replay a.2 cs = some (v.1,d) ∧ recover d = some v.2 ∧
      ∀ k, (recover d).bind (fun y => inspect y k) = inspect v.2 k := by
  obtain ⟨v,eq⟩ := publish_eq h g safe c
  simp only [eq,outcome]
  exact ⟨True.intro,recover_encode v,resume (recover_encode v) cs⟩

theorem procedures (h : capture r = some t) (g : Later r z) (c : Window) :
    publish quick t z c = publish full t z c := by
  simp only [publish,quick_iff h g,full_iff h]

end Durability.Narrow
