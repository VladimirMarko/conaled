import Examples.StyleImage

/-! Execute a compiler request against the selected bank, interrupting
the replacement schedule at any primitive boundary. -/
namespace StyleRepair.Publication.Bank
open Durability Durability.Publication SnapshotBanks Handoff

inductive Command where
  | offer (q : Record Program) (w : Shared.Packet)
  | activate (p : Prepared)

def Command.action (x : Command) (c : Cut) : Action :=
  match x with
  | .offer q w => .offer ⟨q,w,c⟩
  | .activate p => .activate p c

def writes : Reply → Bool
  | .switched | .decision (.submitted .published) => true
  | _ => false

def lost : Command → Reply
  | .offer .. => .decision (.submitted .interrupted)
  | .activate .. => .interrupted

def outcome (s : Owner) (x : Command) (c : Cut) (t : Reply × Owner) :=
  if writes t.1 then
    match c with
    | .complete => t
    | .beforeCommit => (lost x,s)
    | .beforeAck => (lost x,t.2)
  else (t.1,s)

/-- An owner first computes the complete answer privately. Only
publication or activation requires replacement. -/
theorem plan (s : Owner) (x : Command) (c : Cut) :
    let t := step s (x.action .complete)
    step s (x.action c) =
      outcome s x c t := by
  cases x with
  | activate p =>
    cases s with
    | last => rfl
    | first j =>
      simp only [Command.action, step]
      cases finish p j <;> cases c <;> rfl
  | offer q w =>
    cases s with
    | first j =>
      simp only [Command.action, step, Exact.store]
      split
      · rfl
      · simp only [submit]
        split
        · split <;> rfl
        · cases c <;> rfl
    | last g =>
      simp only [Command.action, step, Evidence.deliver]
      split_ifs <;> try rfl
      simp only [History.send]
      split
      · split <;> rfl
      · cases c <;> rfl

inductive Stop where
  | interrupt (n : Nat)
  | finish
  deriving Repr

def Stop.boundary (n : Nat) : Stop → Cut
  | .interrupt k => if k < 2*n+3 then .beforeCommit else .beforeAck
  | .finish => .complete

def replace (d : Disk) (x : Command) (stop : Stop) (t : Reply × Owner) : Reply × Disk :=
  if writes t.1 then
    let v := image t.2
    match stop with
    | .interrupt k => (lost x,(cut d v false k).disk)
    | .finish => (t.1,(cut d v false (replacement v).length).disk)
  else (t.1,d)

theorem replace_eq (d : Disk) (s : Owner) (ok : reload d = some s)
    (x : Command) (stop : Stop) :
    let t := step s (x.action .complete)
    let u := replace d x stop t
    let v := step s (x.action (stop.boundary (image t.2).items.length))
    u.1 = v.1 ∧ reload u.2 = some v.2 := by
  have root := (decode_iff ..).mp ok
  intro t u v
  unfold v u replace
  rw [plan]
  unfold outcome t
  split
  · cases stop with
    | finish => simp [reload,cut_root,replacement_work,Stop.boundary,decode_image]
    | interrupt k =>
      simp only [reload,cut_root,Stop.boundary]
      split_ifs <;> simp [root,decode_image]
  · simp [ok]

abbrev Request := Command × Stop

/-- A malformed selected image fails closed. Every command reloads
the durable root. The volatile buffer is discarded between attempts. -/
def send (d : Disk) (a : Request) : Option Reply × Disk :=
  match reload d with
  | none => (none,d)
  | some s =>
    let t := replace d a.1 a.2 (step s (a.1.action .complete))
    (some t.1,t.2)

def count : Reference → Nat
  | .first h => h.length
  | .last b => b.length

/-- The reference counts the records it would retain on success,
without inspecting either bank or the implementation's planned result. -/
def reference (r : Reference) (a : Request) : Reply × Reference :=
  let n := count (spec r (a.1.action .complete)).2
  spec r (a.1.action (a.2.boundary n))

def Valid (d : Disk) (r : Reference) : Prop :=
  ∃ s, reload d = some s ∧ Represents s r

variable {d : Disk} {r : Reference}

theorem count_eq {s : Owner} (h : Represents s r) : count r = (image s).items.length := by
  cases h <;> simp [count,image]

theorem Valid.next (h : Valid d r) (a : Request) :
    (send d a).1 = some (reference r a).1 ∧ Valid (send d a).2 (reference r a).2 := by
  obtain ⟨s,ok,rep⟩ := h
  have cnt := count_eq (rep.step_eq (a.1.action .complete)).2
  have eq := rep.step_eq (a.1.action
    (a.2.boundary (image (step s (a.1.action .complete)).2).items.length))
  have impl := replace_eq d s ok a.1 a.2
  simp only [send, ok, reference, cnt]
  exact ⟨congrArg some (impl.1.trans eq.1),_,impl.2,eq.2⟩

def run {S Y : Type} (f : S → Request → Y × S) (s : S) : List Request → List Y × S
  | [] => ([],s)
  | a :: as =>
    let t := f s a
    let u := run f t.2 as
    (t.1 :: u.1,u.2)

theorem Valid.history (h : Valid d r) (xs : List Request) :
    (run send d xs).1 = (run reference r xs).1.map some ∧
      Valid (run send d xs).2 (run reference r xs).2 := by
  induction xs generalizing d r with
  | nil => exact ⟨rfl,h⟩
  | cons x xs ih =>
    obtain ⟨reply,next⟩ := h.next x
    obtain ⟨replies,final⟩ := ih next
    exact ⟨congrArg₂ List.cons reply replies,final⟩

def read (d : Disk) (k : Nat × Nat) := (reload d).map fun s => inspect s k

theorem Valid.read_eq (h : Valid d r) (xs : List Request) (k : Nat × Nat) :
    read (run send d xs).2 k = some (inspectFull (run reference r xs).2 k) := by
  obtain ⟨s,ok,rep⟩ := (h.history xs).2
  rw [read,ok,Option.map_some,rep.read_eq]

def start (s : Owner) : Disk := ⟨fun _ => image s,false⟩

theorem initial (h : Log) : Valid (start (.first (h.map Receipt.strip))) (.first h) :=
  ⟨_,decode_image (.first (h.map Receipt.strip)),.first _⟩

/-- Count typed storage operations on the attempted replacement.
Replays and refusals do not issue any bank operations. -/
def operations (d : Disk) (a : Request) : List (Primitive Bool Cell) :=
  match reload d with
  | none => []
  | some s =>
    let t := step s (a.1.action .complete)
    if writes t.1 then
      let ops := replacement (image t.2)
      match a.2 with
      | .finish => ops
      | .interrupt k => ops.take k
    else []

theorem operations_eq (d : Disk) (a : Request) :
    (send d a).2 = ((operations d a).foldl primitive ⟨d,empty false⟩).disk := by
  simp only [send,operations,replace]
  cases reload d with
  | none => rfl
  | some s =>
    dsimp only
    split
    · cases a.2 <;> simp [cut]
    · rfl

theorem work (d : Disk) (a : Request) (s : Owner) (ok : reload d = some s) :
    let t := step s (a.1.action .complete)
    let n := 2*(image t.2).items.length + 3
    (operations d a).length = if writes t.1 then
      match a.2 with
      | .finish => n
      | .interrupt k => min k n
    else 0 := by
  simp only [operations,ok]
  split
  · cases a.2 <;> simp [replacement_work]
  · rfl

theorem operations_allowed (d : Disk) (a : Request) :
    Allowed ⟨d,empty false⟩ (operations d a) := by
  have pre (v : Image) (k : Nat) :
      Allowed ⟨d,empty false⟩ ((replacement v).take k) := by
    have h := replacement_allowed d v false
    apply ((allowed_append _ _ ((replacement v).drop k)).mp ?_).1
    rw [List.take_append_drop]
    exact h
  unfold operations
  split
  · trivial
  · dsimp only
    split
    · cases a.2
      · exact pre _ _
      · exact replacement_allowed ..
    · trivial

end StyleRepair.Publication.Bank
