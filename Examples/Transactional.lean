import Applications.Durability.Transaction
import Examples.Durability

namespace Examples.Transactional
open _root_.Durability _root_.Durability.Transaction Interaction.Events
open Examples.Durability (first second)

abbrev Key := Nat × Nat
abbrev a := first.key
abbrev b := second.key

def log (apart : Bool) : History Key where
  ids := [a,b,(7,12),(7,13)]
  unique := by decide
  status i := if i = (7,12) then .abort else if i = (7,13) then .pending else .commit
  start i := if apart then 2 * i.2 + 1 else 0
  finish i := 2 * i.2 + 2
  interval i := by split <;> omega

/-- Only the owner writes. The other transaction reads and reports the bit. -/
def cell (owner : Key) (observed : Bool) : Client Key Bool (Option Bool) (Option Bool) where
  read i s := if i = owner then none else some s
  answer _ := id
  write i _ s := if i = owner then true else s
  seen i := if i = owner then none else some observed
  reply i := if i = owner then none else some observed

def left := (cell a false).spec
def right := (cell b false).spec

private theorem orders {xs : List Key} {apart}
    (p : xs.Perm (log apart).commits) : xs = [a,b] ∨ xs = [b,a] := by
  change xs.Perm [a,b] at p
  exact List.perm_pair.mp p

theorem left_forced (apart : Bool) (xs : List Key) :
    Witness (log apart) left false true xs ↔ xs = [b,a] := by
  constructor
  · rintro ⟨p, run⟩
    rcases orders p with rfl | rfl
    · obtain ⟨m, w, _, r, _⟩ := run
      have h : m = true := w.2.2
      have j : some false = some m := r.1
      simp [h] at j
    · rfl
  · rintro rfl
    exact ⟨List.Perm.swap _ _ [], false, ⟨rfl,rfl,rfl⟩, true, ⟨rfl,rfl,rfl⟩, rfl⟩

theorem right_forced (apart : Bool) (xs : List Key) :
    Witness (log apart) right false true xs ↔ xs = [a,b] := by
  constructor
  · rintro ⟨p, run⟩
    rcases orders p with rfl | rfl
    · rfl
    · obtain ⟨m, w, _, r, _⟩ := run
      have h : m = true := w.2.2
      have j : some false = some m := r.1
      simp [h] at j
  · rintro rfl
    exact ⟨List.Perm.refl [a,b], false, ⟨rfl,rfl,rfl⟩, true, ⟨rfl,rfl,rfl⟩, rfl⟩

theorem isolated :
    Strict (log false) left false true ∧ Strict (log false) right false true := by
  exact ⟨⟨_, (left_forced _ _).mpr rfl, by simp [Respects,log]⟩,
    ⟨_, (right_forced _ _).mpr rfl, by simp [Respects,log]⟩⟩

theorem skew (apart : Bool) :
    ¬ Serial (log apart) (together left right) (false,false) (true,true) := by
  rintro ⟨xs, run⟩
  obtain ⟨l,r⟩ := (compatible _ _ _ _ _ _).mp run
  have h := ((left_forced _ _).mp l).symm.trans ((right_forced _ _).mp r)
  exact absurd h (by decide)

theorem late :
    Serial (log true) left false true ∧ ¬ Strict (log true) left false true := by
  refine ⟨⟨_, (left_forced _ _).mpr rfl⟩, ?_⟩
  rintro ⟨xs,w,time⟩
  rw [(left_forced _ _).mp w] at time
  exact absurd (List.pairwise_cons.mp time).1 (by simp [log,a,b,first,second,Record.key])

/-- A client observing only individual writes can apply them in either order. -/
def writes (owner : Key) : Action Key Bool :=
  fun i s t => t = if i = owner then true else s

theorem blind :
    Witness (log false) (together (writes a) (writes b)) (false,false) (true,true) [a,b] ∧
    Witness (log false) (together (writes a) (writes b)) (false,false) (true,true) [b,a] :=
  ⟨⟨List.Perm.refl [a,b], (true,false), ⟨rfl,rfl⟩, (true,true), ⟨rfl,rfl⟩, rfl⟩,
   ⟨List.Perm.swap _ _ [], (false,true), ⟨rfl,rfl⟩, (true,true), ⟨rfl,rfl⟩, rfl⟩⟩

def aligned := together (cell a true).spec right

theorem common : Witness (log false) aligned (false,false) (true,true) [a,b] :=
  (compatible _ _ _ _ _ _).mpr
    ⟨⟨List.Perm.refl [a,b], true, ⟨rfl,rfl,rfl⟩, true, ⟨rfl,rfl,rfl⟩, rfl⟩,
     (right_forced _ _).mpr rfl⟩

theorem projected : ∃ v, Witness (log false) (writes a) false v [a,b] ∧ true = v := by
  refine hide common (fun s t => s.1 = t) Prod.fst id (fun _ _ e => e) ?_ rfl
  rintro i x y _ rfl act
  exact ⟨y.1, act.1.2.2, rfl⟩

def transfer : Client Key (Bool × Bool) Bool Bool where
  read i s := if i = a then s.2 else s.1
  answer _ := id
  write i _ s := if i = a then (true,s.2) else (s.1,true)
  seen i := decide (i ≠ a)
  reply i := decide (i ≠ a)

theorem validated : Strict (log false) transfer.spec (false,false) (true,true) := by
  apply transfer.strict
  · simp [log,a,b,first,second,Record.key]
  · exact ⟨(true,false), ⟨rfl,rfl,rfl⟩, (true,true), ⟨rfl,rfl,rfl⟩,
      (true,true), rfl, (true,true), rfl, rfl⟩

open Examples.Durability (appendEvents beforeAck afterAck accepted_recovered_execution checkpoint_tail_two_records)

def events := (beforeAck ++ .acknowledge first :: afterAck) ++ appendEvents second

theorem recovered_order :
    ∃ t z, Interpret Step events initial t ∧ t.cache = some [first,second] ∧ Related t z ∧
      Witness (log false) aligned (false,false) (true,true) (z.history.map Record.key) ∧
      ¬ Serial (log false) (together left right) (false,false) (true,true) := by
  obtain ⟨t, tailRun, cache, _⟩ := checkpoint_tail_two_records
  have run : Interpret Step events initial t := by
    rw [events, interpret_append]
    exact ⟨_, accepted_recovered_execution, tailRun⟩
  obtain ⟨z, rel, w⟩ := Transaction.durable related_initial rfl run
    (h := log false) (op := aligned) (x := (false,false)) (y := (true,true)) common
  exact ⟨t,z,run,cache,rel,w,skew false⟩

/-- Both attempts read the initial snapshot and then install their own field.
This admits the impossible observations even though neither update is lost. -/
def snapshot (c : Client Key Bool (Option Bool) (Option Bool)) : Action Key Bool :=
  fun i s t => c.seen i = c.read i false ∧ c.reply i = c.answer i (c.seen i) ∧
    t = c.write i (c.seen i) s

theorem stale :
    Interpret (together (snapshot (cell a false)) (snapshot (cell b false)))
      [a,b] (false,false) (true,true) ∧
    ¬ Serial (log false) (together left right) (false,false) (true,true) :=
  ⟨⟨(true,false), ⟨⟨rfl,rfl,rfl⟩, ⟨rfl,rfl,rfl⟩⟩,
    (true,true), ⟨⟨rfl,rfl,rfl⟩, ⟨rfl,rfl,rfl⟩⟩, rfl⟩, skew false⟩

/-- Even a common legal product order need not preserve a joint invariant. -/
def exclusive : Action Key (Bool × Bool) :=
  fun i s t => aligned i s t ∧ t ≠ (true,true)

theorem incompatible :
    Witness (log false) aligned (false,false) (true,true) [a,b] ∧
    ¬ Witness (log false) exclusive (false,false) (true,true) [a,b] := by
  refine ⟨common, ?_⟩
  rintro ⟨_, _, _, _, ⟨_, ok⟩, rfl⟩
  exact ok rfl

end Examples.Transactional
