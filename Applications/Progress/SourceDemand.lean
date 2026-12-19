import Applications.Progress.DemandCompilation
import Applications.Progress.RelationalFusion

/-! Bounds between successive yields certify sharing of a filtered source.
The producer clock exposes each rejected or silent step to the consumer. -/
namespace Progress
open Demand Fanout Reader Sequence

variable {A B S T : Type} {f : Producer S A} {g : Producer T B}
  {I : S → Prop} {J : T → Prop} {k m : Nat}

/-- A uniform next-yield bound renewed at each delivery boundary. -/
def Gap (f : Producer S A) (I : S → Prop) (k : Nat) : Prop :=
  ∀ s, I s → ∃ a t n, Evaluates f s (a,t) n ∧ n ≤ k ∧ I t

theorem Gap.productive (h : Gap f I k) {s} (hs : I s) : Productive f s :=
  productive_of_next I (fun x hx => by
    obtain ⟨a,t,n,e,_,ht⟩ := h x hx
    exact ⟨a,t,n,e,ht⟩) s hs

/-- Bound the potential at renewed logical states. An initial budget
alone would only control cumulative work. -/
theorem StreamRefinement.gap {R : S → T → Nat → Prop} {V : A → B → Prop} {P : Nat}
    (h : StreamRefinement f g R V m) (next : Gap g J k)
    (bounded : ∀ ⦃s t p⦄, R s t p → J t → p ≤ P) :
    Gap f (fun s => ∃ t p, R s t p ∧ J t) (P + m*k) := by
  rintro s ⟨t,p,rel,ht⟩
  obtain ⟨b,u,n,e,le,hu⟩ := next t ht
  obtain ⟨⟨a,v⟩,l,q,d,_,r,_,cost⟩ := h.realize rel e
  exact ⟨a,v,l,d,(Nat.le_add_right l q).trans
    (cost.trans (Nat.add_le_add (bounded rel ht) (Nat.mul_le_mul_left m le))),u,q,r,hu⟩

namespace Demand

/-- Two readers discard silent tokens independently. The zip holds
the left yield while the right reader replays its own ticks. -/
def matched (A : Type) : Consumer (Option A) (A × A) (Cursor Unit Unit A) :=
  Demand.zip (filterMap (read (Option A) left) id)
    (filterMap (read (Option A) right) id) Prod.mk

def waiting (A : Type) : Cursor Unit Unit A := ⟨(),(),none⟩

/-- While seeking, both readers will reach the same yield and residual.
While holding, the outstanding lag is exactly the remaining right cost. -/
inductive Aligned (f : Producer S A) (I : S → Prop) (k : Nat) :
    Cursor Unit Unit A × S × S → Int → Prop where
  | seek {a u s t n l} (x : Evaluates f s (a,u) n) (y : Evaluates f t (a,u) l)
      (xn : n ≤ k) (yl : l ≤ k) (hu : I u) :
      Aligned f I k (waiting A,s,t) ((l : Int) - n)
  | held {a u t l} (y : Evaluates f t (a,u) l) (yl : l ≤ k) (hu : I u) :
      Aligned f I k (⟨(),(),some a⟩,u,t) l

theorem aligned_start (h : Gap f I k) {s} (hs : I s) :
    Aligned f I k (waiting A,s,s) 0 := by
  obtain ⟨a,u,n,e,le,hu⟩ := h s hs
  simpa using Aligned.seek e e le le hu

def matchedBound (h : Gap f I k) : SourceBound (matched A) (clock f) k where
  inv := Aligned f I k
  limit := by
    intro y z ok
    cases ok <;> omega
  step := by
    intro y z ok
    cases ok with
    | @seek a u s t n l x y xn yl hu =>
      cases x with
      | done e =>
        simpa [ideal,matched,waiting,zip,filterMap,read,copies,clock,e,charge] using
          Aligned.held y yl hu
      | @next _ v _ i e more =>
        have r := Aligned.seek more y (by omega) yl hu
        simp [ideal,matched,waiting,zip,filterMap,read,copies,clock,e,charge]
        convert r using 1
        · rfl
        · omega
    | @held a u t l y yl hu =>
      cases y with
      | done e =>
        simpa [ideal,matched,waiting,zip,filterMap,read,copies,clock,e,charge] using
          aligned_start h hu
      | @next _ v _ i e more =>
        have r := Aligned.held more (show i ≤ k by omega) hu
        simp [ideal,matched,zip,filterMap,read,copies,clock,e,charge]
        convert r using 1

private theorem seek_cost (h : SourceBound (matched A) (clock f) k)
    (fuel : Nat) {s t : S} {i : Nat}
    (ok : h.inv (waiting A,s,t) i) (enough : k ≤ i + fuel) :
    ∃ a u n, Evaluates f s (a,u) n ∧ i+n ≤ k ∧
      h.inv (⟨(),(),some a⟩,u,t) ((i : Int) + n) := by
  induction fuel generalizing s i with
  | zero =>
    have b := h.limit (h.step ok)
    change ((i : Int) + 1).natAbs ≤ k at b
    omega
  | succ fuel ih =>
    have r := h.step ok
    cases e : f s with
    | inl x =>
      obtain ⟨a,u⟩ := x
      have b := h.limit r
      change ((i : Int) + 1).natAbs ≤ k at b
      refine ⟨a,u,1,.done e,by omega,?_⟩
      simpa [ideal,matched,waiting,zip,filterMap,read,copies,clock,e,charge] using r
    | inr v =>
      have next : h.inv (waiting A,v,t) ((i+1 : Nat) : Int) := by
        simpa [ideal,matched,waiting,zip,filterMap,read,copies,clock,e,charge] using r
      obtain ⟨a,u,n,d,b,post⟩ := ih next (by omega)
      refine ⟨a,u,n+1,.next e d,by omega,?_⟩
      convert post using 1
      omega

private theorem drain (h : SourceBound (matched A) (clock f) k)
    {s x n} (e : Evaluates f s x n)
    (ok : h.inv (⟨(),(),some x.1⟩,x.2,s) n) :
    h.inv (waiting A,x.2,x.2) 0 := by
  induction e with
  | @done s x e =>
    obtain ⟨a,u⟩ := x
    simpa [ideal,matched,waiting,zip,filterMap,read,copies,clock,e,charge] using h.step ok
  | next e _ ih =>
    apply ih
    simpa [ideal,matched,zip,filterMap,read,copies,clock,e,charge] using h.step ok

/-- For this specific left-first observation, the renewable bound
is also necessary for a source certificate at the given seed. -/
theorem matched_iff (f : Producer S A) (s : S) (k : Nat) :
    (∃ h : SourceBound (matched A) (clock f) k, h.inv (waiting A,s,s) 0) ↔
      ∃ I, Gap f I k ∧ I s := by
  constructor
  · rintro ⟨h,ok⟩
    refine ⟨fun t => h.inv (waiting A,t,t) 0,?_,ok⟩
    intro t ht
    obtain ⟨a,u,n,e,b,r⟩ := seek_cost h k (s := t) (t := t) (i := 0) ht (by omega)
    exact ⟨a,u,n,e,by omega,drain h e (by simpa using r)⟩
  · rintro ⟨I,next,hs⟩
    exact ⟨matchedBound next,aligned_start next hs⟩

/-- Completeness for a fixed source. Closing the invariant over all
finite continuations is a proof device and need not be computable. -/
theorem sourceBound_iff {Q : Type} (p : Consumer A B Q) (c : Coalgebra S A)
    (q : Q) (s : S) (k : Nat) :
    (∃ h : SourceBound p c k, h.inv (q,s,s) 0) ↔
      ∀ ds, Fits k 0 0 (requests (Feedback.run (ideal p c) (q,s,s) ds).1) := by
  constructor
  · rintro ⟨h,init⟩ ds
    exact (h.resume s (h.start s init) ds).1
  · intro all
    let inv := fun (y : Q × S × S) (z : Int) => ∀ ds : List Unit,
      let rs := requests (Feedback.run (ideal p c) y ds).1
      (z + rs.count left - rs.count right).natAbs ≤ k
    have limit {y z} (e : inv y z) : z.natAbs ≤ k := by
      simpa [requests,Feedback.run] using e []
    have step {y z} (e : inv y z) :
        inv (ideal p c y ()).2 (z + charge (p.ask y.1)) := by
      intro ds
      have b := e (()::ds)
      rcases y with ⟨q,t⟩
      simp only [Feedback.run,requests,List.map_cons,List.count_cons,ideal] at b ⊢
      cases d : p.ask q <;> simp [d,charge] at b ⊢ <;> omega
    refine ⟨⟨inv,limit,step⟩,?_⟩
    intro ds
    have b := all ds _ List.prefix_rfl
    unfold lag at b
    dsimp
    omega

/-- The gap criterion is exact for the prefix test on actual schedules. -/
theorem matched_fits_iff (f : Producer S A) (s : S) (k : Nat) :
    (∀ ds, Fits k 0 0 (requests (Feedback.run (ideal (matched A) (clock f))
      (waiting A,s,s) ds).1)) ↔ ∃ I, Gap f I k ∧ I s :=
  (sourceBound_iff _ _ _ _ _).symm.trans (matched_iff f s k)

open Feedback

private theorem left_run {s x n} (e : Evaluates f s x n) (t : S) :
    let z := run (ideal (matched A) (clock f)) (waiting A,s,t) (List.replicate n ())
    z.1.filterMap (fun a => a.2.2) = [] ∧ z.2 = (⟨(),(),some x.1⟩,x.2,t) := by
  induction e with
  | @done s x e =>
    obtain ⟨a,u⟩ := x
    simp [run,ideal,matched,waiting,zip,filterMap,read,copies,clock,e]
  | next e _ ih =>
    rw [List.replicate_succ]
    simpa [run,ideal,matched,waiting,zip,filterMap,read,copies,clock,e] using ih

private theorem right_run {s x n} (e : Evaluates f s x n) (t : S) (a : A) :
    let z := run (ideal (matched A) (clock f)) (⟨(),(),some a⟩,t,s) (List.replicate n ())
    z.1.filterMap (fun b => b.2.2) = [(a,x.1)] ∧ z.2 = (waiting A,t,x.2) := by
  induction e with
  | @done s x e =>
    obtain ⟨b,u⟩ := x
    simp [run,ideal,matched,waiting,zip,filterMap,read,copies,clock,e]
  | next e _ ih =>
    rw [List.replicate_succ]
    simpa [run,ideal,matched,waiting,zip,filterMap,read,copies,clock,e] using ih

/-- Every delivered prefix gives exactly the diagonal pairs after twice
the source ticks. The private cursors meet again at the source residual. -/
theorem paired_delivery {s xs t n} (d : Delivers f s xs t n) :
    let z := run (ideal (matched A) (clock f)) (waiting A,s,s) (List.replicate (2*n) ())
    z.1.filterMap (fun b => b.2.2) = xs.map (fun a => (a,a)) ∧ z.2 = (waiting A,t,t) := by
  induction d with
  | nil => exact ⟨rfl,rfl⟩
  | @cons s u t a xs k l e _ ih =>
    obtain ⟨lout,lstate⟩ := left_run e s
    obtain ⟨rout,rstate⟩ := right_run e u a
    rw [Nat.mul_add,two_mul k,List.replicate_add,List.replicate_add]
    simp only [run_append,lstate,rstate,List.filterMap_append,lout,rout,List.nil_append,
      List.cons_append,List.map_cons,List.cons.injEq,true_and]
    exact ih

theorem compiled_delivery (h : Gap f I k) {s xs t n} (hs : I s)
    (d : Delivers f s xs t n) :
    let z := run (Demand.compile (matched A) k (clock f)) (waiting A,empty s)
      (List.replicate (2*n) ())
    z.1.filterMap (fun b => b.bind fun a => a.2.2) = xs.map (fun a => (a,a)) := by
  let b := matchedBound h
  have eq := (b.resume s (b.start s (aligned_start h hs)) (List.replicate (2*n) ())).2.1
  dsimp only
  rw [eq,List.filterMap_map]
  exact (paired_delivery d).1

end Demand
end Progress
