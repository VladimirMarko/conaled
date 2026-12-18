import Examples.Transactional
import SquareKit.RelationTransport
import Applications.FRP.Idle

/-! Executable two-client schedules, with time measured in service rounds. -/
open FRPSpec.Frontier.Trace
namespace Examples.Timed
def service : Schedule := fun _ => some .left

theorem elapsed (n : Nat) : count service .left n = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [count, service] at ih ⊢; exact ih

theorem deadline (k n work : Nat) (hw : 0 < work) :
    work ≤ count (idle k service) .left n ↔ k + work ≤ n := by
  rw [count_idle, elapsed]
  omega

open _root_.Durability.Transaction Examples.Transactional

inductive Policy | early | ordered deriving DecidableEq, Repr

/-- Both requests start together. The second may be held back by the caller
until the first publishes. A third attempt will be discarded. -/
structure Offer where
  hold : Bool
  idleTicks : Nat
  deriving Repr

inductive Op | readA | readB | putA | putB | discard
  deriving Repr

structure Machine where
  store : Bool × Bool := (false,false)
  readA : Option Bool := none
  readB : Option Bool := none
  outcomes : List (Key × Bool) := []
  deriving Repr

def step (m : Machine) : Op → Machine
  | .readA => {m with readA := some m.store.2}
  | .readB => {m with readB := some m.store.1}
  | .putA => {m with store := (true,m.store.2), outcomes := m.outcomes ++ [(a,true)]}
  | .putB => {m with store := (m.store.1,true), outcomes := m.outcomes ++ [(b,true)]}
  | .discard => {m with outcomes := m.outcomes ++ [((7,12),false)]}

open Op in
def schedule (p : Policy) (hold : Bool) : List (List Op) :=
  if p = .early ∧ hold = false then [[readA,readB],[putA,putB],[discard]]
  else [[readA],[putA],[readB],[putB],[discard]]

def play (ticks : List (List Op)) : Machine :=
  ticks.foldl (fun m ops => ops.foldl step m) {}

def cost (p : Policy) (o : Offer) := (schedule p o.hold).length

def byDeadline (p : Policy) (o : Offer) (n : Nat) :=
  play ((schedule p o.hold).take (count (idle o.idleTicks service) .left n))

/-- Results at batch delivery include the ordered commit and abort reports. -/
def Finished (m : Machine) : Prop :=
  m.outcomes = [(a,true),(b,true),((7,12),false)] ∧ m.store = (true,true)

/-- All invocations are at zero, with replies released together. -/
def batch (n : Nat) : History Key where
  ids := (log false).ids
  unique := (log false).unique
  status := (log false).status
  start _ := 0
  finish _ := n
  interval _ := Nat.zero_le _

def Accurate (m : Machine) (n : Nat) : Prop :=
  ∃ x y, m.readA = some x ∧ m.readB = some y ∧
    Strict (batch n) (together (cell a y).spec (cell b x).spec) (false,false) m.store

theorem serial_test (p : Policy) (o : Offer) (n : Nat) :
    Accurate (play (schedule p o.hold)) n ↔ p = .ordered ∨ o.hold = true := by
  rcases o with ⟨h,k⟩
  cases p <;> cases h
  · constructor
    · rintro ⟨x,y,hx,hy,xs,w,_⟩
      change some false = some x at hx
      change some false = some y at hy
      cases hx
      cases hy
      exact (skew false ⟨xs,w⟩).elim
    · simp
  all_goals
    exact iff_of_true ⟨false,true,rfl,rfl,[a,b],common,by simp [Respects,batch]⟩ (by simp)

theorem ready (p : Policy) (o : Offer) (n : Nat) :
    Finished (byDeadline p o n) ↔ o.idleTicks + cost p o ≤ n := by
  have pos : 0 < cost p o := by simp [cost,schedule]; split <;> simp
  rw [← deadline _ _ _ pos]
  unfold byDeadline
  generalize count _ _ _ = t
  cases o with
  | mk h k =>
    cases p <;> cases h <;>
      match t with
      | 0 | 1 | 2 | 3 | 4 | _+5 => simp [Finished,play,schedule,step,cost,List.take]

def Weak (m : Machine) : Prop := m.store = (true,true)

def Strong (n : Nat) (m : Machine) : Prop := Finished m ∧ Accurate m n

theorem strong_iff (p : Policy) (o : Offer) (n : Nat) :
    Strong n (byDeadline p o n) ↔
      o.idleTicks + cost p o ≤ n ∧ (p = .ordered ∨ o.hold = true) := by
  unfold Strong
  rw [ready]
  refine and_congr_right fun ok => ?_
  have pos : 0 < cost p o := by simp [cost,schedule]; split <;> simp
  rw [byDeadline,List.take_of_length_le ((deadline _ _ _ pos).mpr ok),serial_test]

open SquareKit.RelationTransport

def Permit (offers : Set Offer) (p : Policy) (run : Policy × Offer) :=
  run.1 = p ∧ run.2 ∈ offers

def Execute (n : Nat) (run : Policy × Offer) (m : Machine) :=
  byDeadline run.1 run.2 n = m

def Meets (offers : Set Offer) (n : Nat) (want : Machine → Prop) (p : Policy) :=
  p ∈ requirement (Relation.Comp (Permit offers) (Execute n)) {m | want m}

theorem all_runs (offers : Set Offer) (n : Nat) (want : Machine → Prop) (p : Policy) :
    Meets offers n want p ↔ ∀ o ∈ offers, want (byDeadline p o n) := by
  rw [Meets, requirement_comp]
  constructor
  · intro h o ho
    exact h (p,o) ⟨rfl,ho⟩ _ rfl
  · rintro h ⟨q,o⟩ ⟨e,ho⟩ m rfl
    change q = p at e
    subst q
    exact h o ho

theorem admission (offers : Set Offer) (n : Nat) (p : Policy) :
    Meets offers n (Strong n) p ↔
      ∀ o ∈ offers, o.idleTicks + cost p o ≤ n ∧ (p = .ordered ∨ o.hold = true) := by
  simp only [all_runs, strong_iff]

/-- Availability covers each whole recipe, including the required atomic
writes and delivery. An empty offer list cannot authorize an execution. -/
def eligible (offers : List Offer) (n : Nat) (available : Policy → Bool) (p : Policy) :=
  available p && !offers.isEmpty && offers.all fun o =>
    decide (o.idleTicks + cost p o ≤ n) && (decide (p = .ordered) || o.hold)

def choose (offers : List Offer) (n : Nat) (available : Policy → Bool) :=
  [Policy.ordered, .early].filter (eligible offers n available)

theorem selection (offers : List Offer) (n : Nat) (available : Policy → Bool) (p : Policy) :
    p ∈ choose offers n available ↔ available p ∧ offers ≠ [] ∧
      Meets {o | o ∈ offers} n (Strong n) p := by
  cases p <;> simp [choose, eligible, admission, and_assoc]

theorem conflict :
    Weak (byDeadline .early ⟨false,0⟩ 3) ∧
    Finished (byDeadline .early ⟨false,0⟩ 3) ∧
    Accurate (play (schedule .ordered false)) 5 ∧
    ¬ Finished (byDeadline .ordered ⟨false,0⟩ 3) ∧
    ¬ ∃ p, Meets {⟨false,0⟩} 3 (Strong 3) p := by
  refine ⟨rfl, ⟨rfl,rfl⟩, (serial_test .ordered ⟨false,0⟩ 5).mpr (Or.inl rfl),
    fun h => absurd ((ready _ _ _).mp h) (by decide), ?_⟩
  rintro ⟨p,h⟩
  have bad := (admission _ _ _).mp h ⟨false,0⟩ rfl
  cases p <;> simp [cost,schedule] at bad

theorem no_bound (p : Policy) (n : Nat) : ¬ Meets Set.univ n (Strong n) p := by
  intro h
  have bad := ((admission _ _ _).mp h ⟨true,n+1⟩ trivial).1
  simp at bad
  omega

theorem changed_clock :
    choose [⟨false,0⟩] 5 (fun _ => true) = [.ordered] ∧
    choose [⟨false,0⟩,⟨false,1⟩] 5 (fun _ => true) = [] ∧
    choose [⟨false,0⟩,⟨false,1⟩] 6 (fun _ => true) = [.ordered] ∧
    choose [⟨true,0⟩] 5 (fun _ => true) = [.ordered,.early] ∧
    choose [⟨false,0⟩] 5 (fun p => decide (p = .early)) = [] := by decide

/-- Independent milestones after subtracting the initial wait. These tables
specify even partially observed states without executing any instructions. -/
def reference (p : Policy) (o : Offer) (n : Nat) : Machine :=
  let t := n - o.idleTicks
  let one := [(a,true)]
  let both := [(a,true),(b,true)]
  let done := [(a,true),(b,true),((7,12),false)]
  match p, o.hold, t with
  | _, _, 0 => {}
  | .early, false, 1 => ⟨(false,false),some false,some false,[]⟩
  | .early, false, 2 => ⟨(true,true),some false,some false,both⟩
  | .early, false, _ => ⟨(true,true),some false,some false,done⟩
  | _, _, 1 => ⟨(false,false),some false,none,[]⟩
  | _, _, 2 => ⟨(true,false),some false,none,one⟩
  | _, _, 3 => ⟨(true,false),some false,some true,one⟩
  | _, _, 4 => ⟨(true,true),some false,some true,both⟩
  | _, _, _ => ⟨(true,true),some false,some true,done⟩

theorem prefixes (p : Policy) (o : Offer) (n : Nat) :
    byDeadline p o n = reference p o n := by
  rw [byDeadline, count_idle, elapsed]
  unfold reference
  generalize n - o.idleTicks = t
  cases o with
  | mk h k =>
    cases p <;> cases h <;>
      match t with
      | 0 | 1 | 2 | 3 | 4 | _+5 => simp [List.take,schedule]; rfl

/-- A direct store reader can see the writes before batch delivery. -/
theorem weak_iff (p : Policy) (o : Offer) (n : Nat) :
    Weak (byDeadline p o n) ↔ o.idleTicks + cost p o ≤ n + 1 := by
  rw [prefixes, Weak]
  unfold reference
  generalize ht : n - o.idleTicks = t
  rcases o with ⟨h,k⟩
  cases p <;> cases h <;>
    match t with
    | 0 | 1 | 2 | 3 | 4 | _+5 => simp [cost,schedule] at *; omega

theorem conditional (available : Policy → Bool) :
    Policy.ordered ∈ choose [⟨false,0⟩] 5 available ↔ available .ordered := by
  simp [selection, admission, cost, schedule]

/-- Stopping before the abort report preserves both reads and the final store. -/
theorem lost_abort :
    let m := byDeadline .ordered ⟨false,0⟩ 4
    Weak m ∧ Accurate m 4 ∧ ¬ Strong 4 m := by
  refine ⟨(weak_iff .ordered ⟨false,0⟩ 4).mpr (by decide),
    ⟨false,true,rfl,rfl,[a,b],common,by simp [Respects,batch]⟩, ?_⟩
  exact fun h => absurd h.1.1 (by decide)

theorem selected_runs :
    Policy.ordered ∈ choose [⟨false,0⟩,⟨true,1⟩] 6 (fun _ => true) ∧
    Meets {o | o ∈ ([⟨false,0⟩,⟨true,1⟩] : List Offer)} 6 (Strong 6) .ordered := by
  have ok : Policy.ordered ∈ choose [⟨false,0⟩,⟨true,1⟩] 6 (fun _ => true) := by decide
  exact ⟨ok, ((selection _ _ _ _).mp ok).2.2⟩

end Examples.Timed
