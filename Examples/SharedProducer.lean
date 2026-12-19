import Applications.Progress.FanoutCapacity
import Examples.RelationalZip

/-! Fan-out after fusion. Each reader chooses its own sign and pull
schedule. The shared cache stores magnitudes and silent slots. -/
namespace Examples.SharedProducer
open Progress Feedback Fanout Reader StreamRefinement Sequence SpineObservations
open Examples.RelationalStreams SquareKit PartialSpine

abbrev ticks := Fanout.clock physical
def initial : Shared Phase (Option Nat) := empty (false,0)

theorem issued (n i : Nat) :
    Delivers physical (false,2*i) (unfold RelationalZip.values i n)
      (false,2*(i+n)) (4*n) := by
  induction n generalizing i with
  | zero => exact .nil _
  | succ n ih =>
    simpa [unfold,RelationalZip.values,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      using Delivers.cons (RelationalZip.slow_next i) (ih (i+1))

/-- Clocked sharing and an output-only coalgebra agree at delivery
boundaries. They expose different opportunities to pause. -/
theorem at_boundary (ds ys : List Reader) (r : Reader)
    (aligned : ds.count r = 4 * ys.count r) :
    received physical (false,0) ds r =
      select r (run (share RelationalZip.values) (empty 0) ys).1 := by
  rw [per_reader]
  exact (receive_delivery (issued _ 0) ds r aligned).1

theorem reading (ds : List Reader) (r : Reader) (b : Bool) (n : Nat)
    (requests : ds.count r = 4*n) :
    List.Forall₂ Magnitude (received physical (false,0) ds r)
      (unfold (outputs b) 0 n) := by
  rw [(receive_delivery (issued n 0) ds r requests).1]
  obtain ⟨xs,_,_,d,v,_⟩ := budget b n
  have len : xs.length = (unfold RelationalZip.values 0 n).length := by
    rw [v.length_eq,unfold_length,unfold_length]
  exact (d.prefix_of_length_le (issued n 0) len.le |>.eq_of_length len) ▸ v

theorem two_readers (ds : List Reader) (a b : Bool) (i j : Nat)
    (first : ds.count left = 4*i) (second : ds.count right = 4*j) :
    List.Forall₂ Magnitude (received physical (false,0) ds left) (unfold (outputs a) 0 i) ∧
    List.Forall₂ Magnitude (received physical (false,0) ds right) (unfold (outputs b) 0 j) ∧
    (run (share ticks) initial ds).2.pulls = 4 * max i j ∧
    retained (run (share ticks) initial ds).2 = 4 * lag i j := by
  obtain ⟨work,_,space,_⟩ := accounting ticks (false,0) ds
  rw [first,second] at work space
  exact ⟨reading ds left a i first,reading ds right b j second,
    work.trans (by omega),space.trans (by unfold lag; omega)⟩

theorem pipeline (r : Reader) (x : PartialSpine Nat) :
    x ∈ (plan odd twice ⟨Phase,(false,0),embed (paused count)⟩).fold semantic
        (fun _ => decode) ↔
      ∃ ds, x ≤ openPrefix (received physical (false,0) ds r) := by
  rw [← fuse_square]
  exact Fanout.meaning _ _ _ _

theorem forever (ds : Stream Reader) :
    output (sharedMachine ticks (false,0)) ds = output (independent ticks (false,0)) ds := by
  funext n
  exact (Fanout.square ticks (false,0)).preserves (r := ds) (s := ds) (fun _ => rfl) n

/-- The right reader overtakes the left between chunks. -/
def before := [left,left,right]
def after := [right,right,right,left,left]

example :
    let x := run (share ticks) initial before
    let y := run (share ticks) x.2 after
    (x.1 ++ y.1,y.2) = run (share ticks) initial (before ++ after) ∧
      y.2.pulls = 4 ∧ retained y.2 = 0 := by
  exact ⟨(run_append _ _ _ _).symm,rfl,rfl⟩

example : Fits 2 0 0 (before ++ after) := by
  apply (accepts_iff 2 ticks (false,0) 0 0 _ (by decide)).mp
  rfl

example : ¬ Fits 1 0 0 (before ++ after) := by
  intro h
  exact absurd (h [left,left] ⟨[right,right,right,right,left,left],rfl⟩) (by decide)

example :
    (run (bounded 1 ticks) initial [left,left,right,left]).1 =
      [some (left,none),none,some (right,none),some (left,none)] := rfl

example (ds : List Reader) :
    let z := run (bounded 2 ticks) initial ds
    retained z.2 ≤ 2 ∧ run (share ticks) initial (accepted z.1) = (z.1.filterMap id,z.2) :=
  safe_replay 2 ticks (false,0) 0 0 ds (by decide)

/-- A finite input word followed by zeros. Every word of the chosen
length reaches the same exhausted source state. -/
def tape : Coalgebra (List Bool) Bool
  | [] => (false,[])
  | x::xs => (x,xs)

theorem exhaust (xs : List Bool) :
    unfold tape xs xs.length = xs ∧ advance tape xs xs.length = [] := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih => simp [unfold,advance,tape,ih.1,ih.2]

def checkpoint (n : Nat) (w : Fin n → Bool) :=
  (run (share tape) (empty (List.ofFn w)) (List.replicate n left)).2

theorem exhausted (n : Nat) (w : Fin n → Bool) :
    (checkpoint n w).cursor = [] ∧ (checkpoint n w).rhs = List.ofFn w := by
  have e := exhaust (List.ofFn w)
  rw [List.length_ofFn] at e
  simp [checkpoint,sharing,frontier,List.count_replicate,e.1,e.2,advance]

def recover (n : Nat) (x : Shared (List Bool) Bool) :=
  select right (run (share tape) x (List.replicate n right)).1

theorem recovery (n : Nat) (w : Fin n → Bool) :
    recover n (checkpoint n w) = List.ofFn w := by
  have e := (exhaust (List.ofFn w)).1
  rw [List.length_ofFn] at e
  exact (catch_up tape (List.ofFn w) n).1.trans e

theorem bits {M : Type} [Fintype M] (n : Nat)
    (save : Shared (List Bool) Bool → M) (drain : M → List Bool)
    (correct : ∀ w, drain (save (checkpoint n w)) = recover n (checkpoint n w)) :
    2^n ≤ Fintype.card M := by
  simpa using checkpoint_bound n (save ∘ checkpoint n) drain
    (fun w => (correct w).trans (recovery n w))

/-- A full buffer blocks the leader, but the lagging reader frees a
slot. Retrying then agrees with the unbounded machine on accepted pulls. -/
example :
    (run (bounded 1 count) (empty 0) [left,left,right,left]).1 =
      [some (left,0),none,some (right,0),some (left,1)] := rfl

example :
    received physical (false,0) (before ++ after) right =
      select right (run (share RelationalZip.values) (empty 0) [left,right]).1 :=
  at_boundary _ _ right rfl

example : (run (share ticks) initial (before ++ after)).2.pulls = 4 ∧
    retained (run (share ticks) initial (before ++ after)).2 = 0 :=
  (two_readers (before ++ after) false true 1 1 rfl rfl).2.2

theorem savings (ds : List Reader) :
    let x := (run (share (meter ticks)) (empty ((false,0),0)) ds).2
    let y := (run (copies (meter ticks)) (((false,0),0),((false,0),0)) ds).2
    x.cursor.2 + min (ds.count left) (ds.count right) = y.1.2 + y.2.2 :=
  (source_calls ticks (false,0) ds).2

theorem overflow (cap : Nat) :
    none ∈ (run (bounded cap ticks) initial
      (List.replicate (cap+1) left ++ List.replicate (cap+1) right)).1 := by
  by_contra no
  exact burst cap ((no_refusal_iff cap ticks (false,0) 0 0 _ (Nat.zero_le _)).mp no)

example : ∀ pre, pre <+: before ++ after → retained (run (share ticks) initial pre).2 ≤ 2 :=
  (peak_iff 2 ticks (false,0) _).mp (by decide)

/-- A naive single cursor gives the second reader the second occurrence. -/
example :
    (run (share count) (empty 0) [left,right]).1 = [(left,0),(right,0)] ∧
    (run (fun s d => ((d,s),s+1)) 0 [left,right]).1 = [(left,0),(right,1)] :=
  ⟨rfl,rfl⟩

example : ¬ ∃ (save : Shared (List Bool) Bool → Bool) (drain : Bool → List Bool),
    ∀ w, drain (save (checkpoint 2 w)) = recover 2 (checkpoint 2 w) := by
  rintro ⟨save,drain,ok⟩
  have h := bits 2 save drain ok
  simp at h

end Examples.SharedProducer
