import Applications.Progress.DemandCompilation
import Examples.SharedProducer

/-! A filtered inner zip can retry while the outer zip holds a value.
Reader positions count source transitions, including silent ones. -/
namespace Examples.StreamDemand
open Progress Demand Fanout Reader Feedback Sequence

abbrev L := read Nat left
abbrev R := read Nat right
abbrev pair := Demand.zip L R Nat.add
def keep (x : Nat) := if 3 ≤ x then some x else none
abbrev middle := Demand.zip (Demand.filterMap pair keep) R Nat.add
abbrev plan := Demand.zip L middle Nat.add

abbrev initial : Cursor Unit (Cursor (Cursor Unit Unit Nat) Unit Nat) Nat :=
  ⟨(),⟨⟨(),(),none⟩,(),none⟩,none⟩

abbrev pairs := (leaf Nat left).zip (leaf Nat right) Nat.add
abbrev inner := (pairs.filterMap keep).zip (leaf Nat right) Nat.add

/-- The two slots come from the outer and innermost held charges.
The filtered pair contributes zero per completed output. -/
def certificate : Bound plan 0 2 := (leaf Nat left).zip inner Nat.add

theorem ready : certificate.inv initial 0 :=
  Bound.zip_start _ _ _ (q := ()) rfl
    (Bound.zip_start (pairs.filterMap keep) (leaf Nat right) Nat.add
      (Bound.zip_start (leaf Nat left) (leaf Nat right) Nat.add (q := ()) (t := ()) rfl rfl)
      (t := ()) rfl)

abbrev counter : Coalgebra Nat Nat := fun n => (n,n+1)
def ticks (n : Nat) := List.replicate n ()

theorem finite (ds : List Unit) :
    let a := run (Demand.compile plan 2 counter) (initial,empty 0) ds
    let b := run (ideal plan counter) (initial,0,0) ds
    Fits 2 0 0 (requests b.1) ∧ a.1 = b.1.map some := by
  obtain ⟨fits,agree,_⟩ := certificate.resume counter 0 (certificate.start counter 0 ready) ds
  exact ⟨fits,agree⟩

theorem forever (ds : Stream Unit) (n : Nat) :
    output ⟨fun (d,x) => Demand.compile plan 2 counter x d,(initial,empty 0)⟩ ds n =
      some (output ⟨fun (d,y) => ideal plan counter y d,(initial,0,0)⟩ ds n) :=
  (certificate.square counter 0 ready).preserves (r := ds) (s := ds) (fun _ => rfl) n

/-- The rejected sum 1 is followed by 3. The final right pull adds 2. -/
example :
    let xs := (run (ideal plan counter) (initial,0,0) (ticks 6)).1
    requests xs = [left,left,right,left,right,right] ∧
    xs.filterMap (fun e => e.2.2) = [5] ∧
    (run (Demand.compile plan 2 counter) (initial,empty 0) (ticks 6)).1 = xs.map some :=
  ⟨rfl,rfl,(finite _).2⟩

example :
    let a := run (Demand.compile plan 2 counter) (initial,empty 0) (ticks 2)
    let b := run (ideal plan counter) (initial,0,0) (ticks 2)
    a.2.1.held = some 0 ∧ a.2.1.right.left.held = some 1 ∧
    retained a.2.2 = 2 ∧
    (run (Demand.compile plan 2 counter) a.2 (ticks 4)).1 =
      (run (ideal plan counter) b.2 (ticks 4)).1.map some := by
  obtain ⟨_,_,post⟩ := certificate.resume counter 0 (certificate.start counter 0 ready) (ticks 2)
  exact ⟨rfl,rfl,rfl,(certificate.resume counter 0 post (ticks 4)).2.1⟩

example :
    (run (Demand.compile plan 1 counter) (initial,empty 0) (ticks 2)).1 =
      [some (left,0,none),none] ∧
    retained (run (Demand.compile plan 2 counter) (initial,empty 0) (ticks 6)).2.2 = 0 :=
  ⟨rfl,rfl⟩

/-- A selective left reader balanced by two right pulls. The
certificate is conservative because child peaks need not coincide. -/
abbrev sampled := Demand.zip (everySecond (read (Option Nat) left))
  (Demand.zip (read (Option Nat) right) (read (Option Nat) right) Prod.mk) Prod.mk

abbrev seed : Cursor (Unit × Bool) (Cursor Unit Unit (Option Nat)) (Option Nat) :=
  ⟨((),false),⟨(),(),none⟩,none⟩

def periodic : Bound sampled 0 4 :=
  (leaf _ left).everySecond.zip ((leaf _ right).zip (leaf _ right) Prod.mk) Prod.mk

theorem phased : periodic.inv seed 0 :=
  Bound.zip_start (leaf (Option Nat) left).everySecond _ Prod.mk
    (q := ((),false)) ⟨0,rfl,rfl⟩
    (Bound.zip_start (leaf _ right) (leaf _ right) Prod.mk (q := ()) (t := ()) rfl rfl)

example :
    let c := SharedProducer.ticks
    let a := run (Demand.compile sampled 4 c) (seed,empty (false,0)) (ticks 8)
    let b := run (ideal sampled c) (seed,(false,0),(false,0)) (ticks 8)
    a.1 = b.1.map some ∧
      b.1.filterMap (fun e => e.2.2) = [(none,none,none),(some 2,none,some 2)] :=
  ⟨(periodic.resume _ _ (periodic.start _ _ phased) _).2.1,rfl⟩

/-- Dropping replies on just one branch makes the source relevant. -/
def untilTrue (r : Reader) := Demand.filterMap (read Bool r)
  (fun b => if b then some b else none)

def test := Demand.zip (untilTrue left) (read Bool right) Prod.mk

def start : Cursor Unit Unit Bool := ⟨(),(),none⟩
def constant (b : Bool) : Coalgebra Unit Bool := fun _ => (b,())
def schedule (b : Bool) (n : Nat) :=
  requests (run (ideal test (constant b)) (start,(),()) (ticks n)).1

theorem rejects (n : Nat) : schedule false n = List.replicate n left := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    exact congrArg (List.cons left) ih

theorem unbounded (k : Nat) : ¬ Fits k 0 0 (schedule false (k+1)) := by
  rw [rejects]
  intro fits
  have h := fits _ List.prefix_rfl
  simp [List.count_replicate,lag] at h
  omega

theorem alternating (n : Nat) : Fits 1 0 0 (schedule true n) := by
  match n with
  | 0 =>
    intro xs hx
    change xs <+: [] at hx
    have : xs = [] := by simpa using hx
    subst xs
    decide
  | 1 =>
    change Fits 1 0 0 [left]
    rw [← no_refusal_iff 1 (constant true) () 0 0 _ (by decide)]
    decide
  | n+2 =>
    change Fits 1 0 0 (left::right::schedule true n)
    rw [fits_cons,fits_cons]
    refine ⟨by decide,by decide,?_⟩
    change Fits 1 1 1 (schedule true n)
    intro xs hx
    have h := alternating n xs hx
    unfold lag at *
    omega

/-- Any certificate for the open consumer would also have to
cover the constantly rejecting input. -/
theorem no_uniform (k : Nat) (h : Bound test 0 k) : ¬ h.inv start 0 := by
  intro ok
  exact unbounded k (h.resume (constant false) () (h.start _ _ ok) (ticks (k+1))).1

/-- Both copies skip the same finite prefix before their first true.
The first completed pair has zero final skew for every seed. -/
def both := Demand.zip (untilTrue left) (untilTrue right) Prod.mk
def countdown : Coalgebra Nat Bool := fun n => (decide (n = 0), n-1)

private theorem first (n j : Nat) :
    let x := run (ideal both countdown) (start,n,j) (ticks (n+1))
    requests x.1 = List.replicate (n+1) left ∧ x.2 = (⟨(),(),some true⟩,0,j) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    refine ⟨?_,ih.2⟩
    rw [List.replicate_succ]
    exact congrArg (List.cons left) ih.1

private theorem second (n : Nat) :
    requests (run (ideal both countdown) (⟨(),(),some true⟩,0,n) (ticks (n+1))).1 =
      List.replicate (n+1) right := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    exact congrArg (List.cons right) ih

theorem transient (k : Nat) :
    let rs := requests (run (ideal both countdown) (start,k,k)
      (ticks (k+1) ++ ticks (k+1))).1
    rs.count left = rs.count right ∧ ¬ Fits k 0 0 rs := by
  have e := first k k
  simp only [run_append,e.2,requests,List.map_append]
  unfold requests at e
  have g := second k
  unfold requests at g
  rw [e.1,g]
  exact ⟨by simp [List.count_replicate],burst k⟩

end Examples.StreamDemand
