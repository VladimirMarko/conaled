import Applications.Durability.Narrowing

/-! One serialized offer may finish between capture and publication.
The reference compares exact histories. The installer only compares
the phase and revision of the selected image. -/
namespace Durability.Narrow
open Upgrade Publication

theorem fresh_append {a : Bool} {xs : Rows} {r : Row}
    (h : Valid a xs) (f : lookup r.key xs = none) (g : Legal a r) :
    Valid a (xs ++ [r]) := by
  constructor
  · rw [List.map_append,List.map_singleton,List.nodup_append]
    refine ⟨h.1, by simp, ?_⟩
    intro k m l p eq
    obtain ⟨e,u,rfl⟩ := List.mem_map.mp m
    have := List.mem_singleton.mp p
    exact lookup_none f e u (eq.trans this)
  · simpa only [List.forall_mem_append,List.forall_mem_singleton] using And.intro h.2 g

structure Offer where
  row : Row
  cut : Cut
  deriving DecidableEq

inductive Answer where
  | value (v : Option Int)
  | submitted (status : Status)
  | refused
  | switched
  | stale
  | already
  | lost
  deriving DecidableEq

private def accept (s : State) (o : Offer) : Answer × State :=
  let u := submit s.rows o.row o.cut
  let rev := if s.rows.length = u.history.length then s.rev else s.rev + 1
  (.submitted u.status,⟨s.active,rev,u.history⟩)

def offer (s : State) (o : Offer) : Answer × State :=
  if lookup o.row.key s.rows ≠ none ∨ Legal s.active o.row then accept s o
  else (.refused,s)

theorem preserves {s : State} (h : Valid s.active s.rows) (o : Offer) :
    let t := (offer s o).2
    Valid t.active t.rows ∧
      (t = s ∨ (t.active = s.active ∧ t.rev = s.rev+1 ∧ t.rows = s.rows ++ [o.row])) := by
  obtain ⟨a,n,xs⟩ := s
  obtain ⟨e,c⟩ := o
  change Valid a xs at h
  cases found : lookup e.key xs with
  | some old => simp [offer,accept,submit,found,h]
  | none =>
    by_cases ok : Legal a e
    · have v := fresh_append h found ok
      cases c <;> simp [offer,accept,submit,found,h,v,ok]
    · simp [offer,found,ok,h]

def race (s : State) : Option Offer → Option Answer × State
  | none => (none,s)
  | some o =>
    let y := offer s o
    (some y.1,y.2)

theorem race_spec {s : State} (h : Valid s.active s.rows) (o : Option Offer) :
    let t := (race s o).2
    Valid t.active t.rows ∧ t.active = s.active ∧
      (t.rev = s.rev ↔ t.rows = s.rows) ∧ (t.rev = s.rev → t = s) := by
  cases o with
  | none => exact ⟨h,rfl,⟨fun _ => rfl,fun _ => rfl⟩,fun _ => rfl⟩
  | some e =>
    obtain ⟨v,u⟩ := preserves h e
    refine ⟨v,?_⟩
    simp only [race]
    rcases u with eq|⟨a,n,r⟩
    · rw [eq]; simp
    · have ne : s.rows ++ [e.row] ≠ s.rows := fun eq => by
        have := congrArg List.length eq
        simp at this
      simp [a,n,r,ne]

inductive Window where
  | copying | staged | lost | complete
  deriving DecidableEq, Repr

def installRef (s t : State) (cut : Window) : Answer × State :=
  if s.active then (.already,t)
  else if ¬ Valid true s.rows then (.refused,t)
  else if cut = .copying ∨ cut = .staged then (.lost,t)
  else if t.rows ≠ s.rows then (.stale,t)
  else (if cut = .lost then .lost else .switched,⟨true,t.rev+1,t.rows⟩)

inductive Draft where
  | active
  | blocked
  | staged (rev : Nat) (frame : Frame)

/-- Call after successful recovery. Only the old phase admits a draft. -/
def prepare (d : Disk) : Draft :=
  if d.active then .active else
  match d.body with
  | .bytes _ => .blocked
  | .old xs =>
    match ready xs with
    | none => .blocked
    | some f => .staged d.rev f

/-- The caller keeps the draft in the same lineage. No unrelated root
with coincident phase and revision may be substituted here. -/
def install (draft : Draft) (t : Disk) (cut : Window) : Answer × Disk :=
  match draft with
  | .active => (.already,t)
  | .blocked => (.refused,t)
  | .staged rev f =>
    if cut = .copying ∨ cut = .staged then (.lost,t)
    else if t.active ∨ t.rev ≠ rev then (.stale,t)
    else (if cut = .lost then .lost else .switched,⟨true,t.rev+1,.bytes f⟩)

def Follows {A : Type} (p : A × State) (q : A × Disk) :=
  Valid p.2.active p.2.rows ∧ q = (p.1,encode p.2)

theorem install_spec {s : State} (h : Valid s.active s.rows) (o : Option Offer) (c : Window) :
    let t := (race s o).2
    Follows (installRef s t c) (install (prepare (encode s)) (encode t) c) := by
  let t := (race s o).2
  obtain ⟨ok,phase,iff,_⟩ := race_spec h o
  change Valid t.active t.rows at ok
  change t.active = s.active at phase
  change t.rev = s.rev ↔ t.rows = s.rows at iff
  change Follows (installRef s t c) (install (prepare (encode s)) (encode t) c)
  by_cases a : s.active = true
  · simp [installRef,prepare,encode,a,install,Follows,ok]
  cases e : ready s.rows with
  | none =>
    have bad : ¬Valid true s.rows := fun g => by
      have := (ready_iff s.rows).mpr g
      simp [e] at this
    simp [installRef,prepare,encode,a,e,bad,install,Follows,ok]
  | some f =>
    have g := (ready_iff s.rows).mp (by rw [e]; rfl)
    have frame : (newestFirst (Record Int8)).encode (s.rows.map narrow) = f := by
      unfold ready at e
      split at e
      · exact Option.some.inj e
      · contradiction
    have off : ¬t.active := by rw [phase]; exact a
    have ok0 : Valid false t.rows := by simpa [off] using ok
    simp only [installRef,prepare,encode,a,g,not_true_eq_false,ite_false,install,off]
    by_cases cut : c = .copying ∨ c = .staged
    · simp [e,ok0,cut,Follows,encode,off]
    by_cases fresh : t.rows = s.rows
    · simp [e,iff,cut,fresh,Follows,encode,g,frame]
    · simp [e,iff,ok0,cut,fresh,Follows,encode,off]

inductive Cmd where
  | get (id : Nat)
  | submit (o : Offer)
  | change (o : Option Offer) (cut : Window)
  deriving DecidableEq

abbrev Reply := Option Answer × Answer

def inspect (s : State) (k : Nat) := (lookup (0,k) s.rows).map Record.payload

def step (s : State) : Cmd → Reply × State
  | .get k => ((none,.value (inspect s k)),s)
  | .submit o =>
    let u := offer s o
    ((none,u.1),u.2)
  | .change o c =>
    let u := race s o
    let t := installRef s u.2 c
    ((u.1,t.1),t.2)

/-- A scheduled racing offer runs even for a blocked or current image.
The retained immutable draft is available while that offer recovers. -/
def runDisk (d : Disk) (cmd : Cmd) : Option (Reply × Disk) := do
  let s ← recover d
  match cmd with
  | .get k => return ((none,.value (inspect s k)),d)
  | .submit o =>
    let t := offer s o
    return ((none,t.1),encode t.2)
  | .change o c =>
    let draft := prepare d
    let u := race s o
    let t := install draft (encode u.2) c
    return ((u.1,t.1),t.2)

theorem runDisk_eq {s : State} (h : Valid s.active s.rows) (cmd : Cmd) :
    let t := step s cmd
    Valid t.2.active t.2.rows ∧ runDisk (encode s) cmd = some (t.1,encode t.2) := by
  unfold runDisk
  rw [recover_encode h]
  cases cmd with
  | get => exact ⟨h,rfl⟩
  | submit o => exact ⟨(preserves h o).1,rfl⟩
  | change o c =>
    obtain ⟨v,eq⟩ := install_spec h o c
    refine ⟨v,?_⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some,step]
    rw [eq]
    rfl

def replies (s : State) : List Cmd → List Reply × State
  | [] => ([],s)
  | c :: cs =>
    let u := step s c
    let v := replies u.2 cs
    (u.1 :: v.1,v.2)

def replay (d : Disk) : List Cmd → Option (List Reply × Disk)
  | [] => some ([],d)
  | c :: cs => do
    let u ← runDisk d c
    let v ← replay u.2 cs
    return (u.1 :: v.1,v.2)

theorem history {s : State} (h : Valid s.active s.rows) (cs : List Cmd) :
    let u := replies s cs
    replay (encode s) cs = some (u.1,encode u.2) ∧ recover (encode u.2) = some u.2 := by
  induction cs generalizing s with
  | nil => exact ⟨rfl,recover_encode h⟩
  | cons c cs ih =>
    obtain ⟨v,eq⟩ := runDisk_eq h c
    have prev := ih v
    exact ⟨by simp [replay,eq,prev.1,replies],prev.2⟩

theorem resume {s : State} {d : Disk} (h : recover d = some s) (cs : List Cmd) :
    let u := replies s cs
    ∃ t, replay d cs = some (u.1,t) ∧ recover t = some u.2 ∧
      ∀ k, (recover t).bind (fun z => inspect z k) = inspect u.2 k := by
  obtain ⟨v,rfl⟩ := canonical h
  obtain ⟨q,e⟩ := history v cs
  exact ⟨_,q,e,fun _ => by rw [e]; rfl⟩

end Durability.Narrow
