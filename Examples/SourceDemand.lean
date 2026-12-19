import Applications.Progress.SourceDemand
import Examples.StreamDemand

/-! Source evidence for a pair of readers of the same fused plan.
The stream alone does not determine the required buffer. -/
namespace Examples.SourceDemand
open Progress Demand Fanout Reader Feedback Sequence SpineObservations
open Examples.RelationalStreams

def LogicalBoundary (s : Reading) := ∃ b i, s = (b,2*i)

theorem selected : Gap logical LogicalBoundary 2 := by
  rintro _ ⟨b,i,rfl⟩
  exact ⟨_,_,_,pair b i,le_rfl,b,i+1,rfl⟩

def RelatedBoundary (x : Phase) := ∃ t p, Route x t p ∧ LogicalBoundary t

/-- The general transfer allows the initial unit of potential to be spent. -/
theorem transferred : Gap physical RelatedBoundary 5 := by
  apply fused.gap (P := 1) selected
  rintro t s p ⟨u,q,r,⟨_,e⟩,⟨_,rfl⟩,rfl⟩ _
  split at e <;> omega

theorem seed : RelatedBoundary (false,0) := ⟨_,_,start false,false,0,rfl⟩

abbrev program := matched Nat
abbrev source := clock physical
abbrev init := (waiting Nat,empty (A := Option Nat) (false,0))
abbrev copiesInit := (waiting Nat,(false,0),(false,0))

theorem compiled (ds : List Unit) :
    let b := run (ideal program source) copiesInit ds
    Fits 5 0 0 (requests b.1) ∧
      (run (Demand.compile program 5 source) init ds).1 = b.1.map some := by
  let h := matchedBound transferred
  obtain ⟨fit,agree,_⟩ := h.resume _ (h.start _ (aligned_start transferred seed)) ds
  exact ⟨fit,agree⟩

/-- A direct proof at physical delivery boundaries improves the bound. -/
def EvenStart (s : Phase) := ∃ i, s = (false,2*i)

theorem direct : Gap physical EvenStart 4 := by
  rintro _ ⟨i,rfl⟩
  exact ⟨_,_,_,RelationalZip.slow_next i,le_rfl,i+1,rfl⟩

theorem minimum (k : Nat) :
    (∀ ds, Fits k 0 0 (requests (run (ideal program source) copiesInit ds).1)) ↔ 4 ≤ k := by
  rw [matched_fits_iff]
  constructor
  · rintro ⟨I,next,hs⟩
    obtain ⟨_,_,_,e,b,_⟩ := next _ hs
    exact (RelationalZip.slow_next 0 |>.unique e).2.trans_le b
  · intro le
    refine ⟨EvenStart,?_,0,rfl⟩
    intro s hs
    obtain ⟨a,t,n,e,b,ht⟩ := direct s hs
    exact ⟨a,t,n,e,b.trans le,ht⟩

theorem forever (ds : Stream Unit) (n : Nat) :
    output ⟨fun (d,x) => Demand.compile program 4 source x d,init⟩ ds n =
      some (output ⟨fun (d,x) => ideal program source x d,copiesInit⟩ ds n) :=
  ((matchedBound direct).square (false,0) (aligned_start direct ⟨0,rfl⟩)).preserves
    (r := ds) (s := ds) (fun _ => rfl) n

open Examples.StreamDemand (ticks)

example :
    let a := run (Demand.compile program 4 source) init (ticks 5)
    let b := run (ideal program source) copiesInit (ticks 5)
    a.2.1.held = some 2 ∧ retained a.2.2 = 3 ∧
      (run (Demand.compile program 4 source) a.2 (ticks 3)).1 =
        (run (ideal program source) b.2 (ticks 3)).1.map some ∧
      (run (ideal program source) b.2 (ticks 3)).1.getLast? =
        some (right,some 2,some (2,2)) := by
  let h := matchedBound direct
  obtain ⟨_,_,post⟩ := h.resume (false,0) (h.start _ (aligned_start direct ⟨0,rfl⟩)) (ticks 5)
  exact ⟨rfl,rfl,(h.resume _ post (ticks 3)).2.1,rfl⟩

example : (run (Demand.compile program 3 source) init (ticks 4)).1.getLast? =
    some none := rfl

example :
    let x := run (Demand.compile program 5 source) init (ticks 16)
    let y := run (ideal program source) copiesInit (ticks 16)
    x.1 = y.1.map some ∧ y.1.filterMap (fun e => e.2.2) = [(2,2),(6,6)] :=
  ⟨(compiled _).2,rfl⟩

/-- Emit i after i silent steps, then start the next, longer wait. -/
def growing : Producer (Nat × Nat) Nat
  | (i,0) => .inl (i,i+1,i+1)
  | (i,r+1) => .inr (i,r)

theorem wait_for (i r : Nat) :
    Evaluates growing (i,r) (i,i+1,i+1) (r+1) := by
  induction r with
  | zero => exact .done rfl
  | succ r ih => exact .next rfl ih

theorem productive : Productive growing (0,0) :=
  productive_of_next (fun _ => True)
    (fun ⟨i,r⟩ _ => ⟨_,_,_,wait_for i r,trivial⟩) _ trivial

theorem same_values : observations growing (0,0) = observations (guarded count) 0 := by
  rw [← embed_square,← embed_square]
  exact (total _ count (fun n => (n,n))
    (fun i => ⟨_,embed_evaluates (wait_for i i)⟩) 0).trans
      (total _ count id (fun i => ⟨1,embed_evaluates (.done rfl)⟩) 0).symm

theorem immediate : Gap (guarded count) (fun _ => True) 1 :=
  fun i _ => ⟨i,i+1,1,.done rfl,le_rfl,trivial⟩

theorem grows (k : Nat) :
    ¬ ∀ ds, Fits k 0 0 (requests (run (ideal program (clock growing))
      (waiting Nat,(0,0),(0,0)) ds).1) := by
  rw [matched_fits_iff]
  rintro ⟨I,next,h0⟩
  have all (i : Nat) : I (i,i) := by
    induction i with
    | zero => exact h0
    | succ i ih =>
      obtain ⟨a,u,n,e,_,hu⟩ := next _ ih
      have eq := (e.unique (wait_for i i)).1
      have et : u = (i+1,i+1) := congrArg Prod.snd eq
      exact et ▸ hu
  obtain ⟨_,_,_,e,le,_⟩ := next _ (all k)
  have eq := (e.unique (wait_for k k)).2
  omega

example :
    (∀ ds, Fits 1 0 0 (requests (run (ideal program (clock (guarded count)))
      (waiting Nat,0,0) ds).1)) ∧ Productive (guarded count) 0 :=
  ⟨(matched_fits_iff _ _ _).mpr ⟨_,immediate,trivial⟩,immediate.productive trivial⟩

/-- The transfer certificate suffices for all delivery lengths. -/
theorem output_pairs (n : Nat) :
    let z := run (Demand.compile program 5 source) init (ticks (8*n))
    z.1.filterMap (fun b => b.bind fun a => a.2.2) =
      (unfold RelationalZip.values 0 n).map (fun a => (a,a)) := by
  simpa [ticks,← Nat.mul_assoc] using compiled_delivery transferred seed
    (SharedProducer.issued n 0)

/-- The open rule cannot certify this consumer at any finite capacity. -/
theorem needs_source (k : Nat) (h : Bound program 0 k) : ¬ h.inv (waiting Nat) 0 := by
  intro ok
  exact grows k ((sourceBound_iff program (clock growing) _ _ _).mp
    ⟨h.onSource _,ok⟩)

end Examples.SourceDemand
