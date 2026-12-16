import Applications.Parallel.PrefixReader

/-! A scheduler parameterized by minimum removal and notification.
Its first instance uses a reversed suffix and an upper bound.
The view agrees with ordinary insertion even when the bound is loose. -/

namespace Applications.Parallel.PrefixDAG.Sparse
namespace FrontierRun

variable {Q M : Type} [Monoid M] [DecidableEq M]
variable (pop : Q → Option (Nat × Q)) (push : Q → List Nat → Q)
variable (read : Nat → Option Gate) (seed : Nat → Measure M) (f : Reader.Read)

def run : Nat → Store M → Q → Store M × List (Nat × Bool)
  | 0,t,_ => (t,[])
  | fuel+1,t,q =>
    match pop q with
    | none => (t,[])
    | some (i,u) =>
      let a := updateAt read seed t i
      let v := if a.2 then push u (f (i+2)) else u
      let z := run fuel a.1 v
      (z.1,(i,a.2)::z.2)

/-- A queue simulation preserves the store and the ordered change trace
through every fuel cutoff. Only changed gates notify their consumers. -/
theorem agrees (rel : Q → List Nat → Prop)
    (remove : ∀ {q xs}, rel q xs → match pop q with
      | none => xs = []
      | some (x,u) => ∃ ys, xs = x::ys ∧ rel u ys)
    (extend : ∀ {q xs}, rel q xs → ∀ ys, rel (push q ys) (notify xs ys).1)
    (fuel : Nat) (t : Store M) {q : Q} {xs : List Nat} (h : rel q xs) :
    let a := Reader.run read seed f fuel t xs
    run pop push read seed f fuel t q = (a.1,Reader.visits a.2) := by
  induction fuel generalizing t q xs with
  | zero => rfl
  | succ k ih =>
    have spec := remove h
    cases e : pop q with
    | none =>
      rw [e] at spec
      rw [run,e,show xs = [] from spec]
      rfl
    | some p =>
      obtain ⟨i,u⟩ := p
      rw [e] at spec
      obtain ⟨ys,rfl,g⟩ := spec
      simp only [run,e,Reader.run,Reader.signal]
      split
      · rw [ih _ (extend g (f (i+2)))]
        rfl
      · rw [ih _ g]
        rfl
end FrontierRun

namespace Pending
structure Queue where
  front : List Nat
  rear : List Nat
  cap : Nat

def view (q : Queue) := q.front ++ q.rear.reverse
def Good (q : Queue) := ∀ i ∈ view q, i ≤ q.cap

def materialize (q : Queue) :=
  match q.rear with
  | [] => q.front
  | _::_ => view q

theorem materialize_eq (q : Queue) : materialize q = view q := by
  unfold materialize
  split
  · simp_all [view]
  · rfl

def add (x : Nat) (q : Queue) : Queue :=
  match q.front with
  | i::_ => if x ≤ i then (if x = i then q else { q with front := x :: q.front })
            else extend x q
  | [] => extend x q
where
  extend (x : Nat) (q : Queue) : Queue :=
    if q.cap < x then ⟨q.front,x :: q.rear,x⟩
    else ⟨(enqueue x (materialize q)).1,[],q.cap⟩

theorem last_only (x : Nat) (ys : List Nat) (h : ∀ i ∈ ys, i < x) :
    (enqueue x ys).1 = ys ++ [x] := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have head := h y List.mem_cons_self
    simp [enqueue,head.not_gt,head.ne',ih (fun i m => h i (.tail _ m))]

theorem extended (x : Nat) {q : Queue} (h : Good q) :
    view (add.extend x q) = (enqueue x (view q)).1 := by
  unfold add.extend
  split
  · rename_i a
    rw [last_only x _ (fun i m => lt_of_le_of_lt (h i m) a)]
    simp [view]
  · simp [view,materialize_eq]

theorem added (x : Nat) {q : Queue} (h : Good q) :
    view (add x q) = (enqueue x (view q)).1 := by
  unfold add
  split
  · rename_i i is e
    split
    · split <;> simp [view,e,enqueue] <;> split_ifs <;> simp_all
      omega
    · exact extended x h
  · exact extended x h

theorem cap_add (x : Nat) {q : Queue} (h : Good q) :
    (add x q).cap = max x q.cap := by
  unfold add
  split
  · rename_i i is e
    have le := h i (by simp [view,e])
    split
    · split <;> simp <;> omega
    · unfold add.extend; split <;> simp <;> omega
  · unfold add.extend; split <;> simp <;> omega

theorem good_add (x : Nat) {q : Queue} (h : Good q) : Good (add x q) := by
  intro i m
  rw [added x h,mem_enqueue] at m
  rw [cap_add x h]
  rcases m with rfl|m
  · exact le_max_left _ _
  · exact (h i m).trans (le_max_right _ _)

def pushAll (q : Queue) (xs : List Nat) := xs.foldl (fun u x => add x u) q

theorem pushed {q : Queue} (h : Good q) (xs : List Nat) :
    Good (pushAll q xs) ∧ view (pushAll q xs) = (notify (view q) xs).1 := by
  induction xs generalizing q with
  | nil => exact ⟨h,rfl⟩
  | cons x xs ih =>
    rw [notify,← added x h]
    exact ih (good_add x h)

def pop (q : Queue) : Option (Nat × Queue) :=
  match q.front with
  | i::is => some (i,{q with front := is})
  | [] => match q.rear.reverse with
          | i::is => some (i,⟨is,[],q.cap⟩)
          | [] => none

theorem popped (q : Queue) :
    match pop q with
    | none => view q = []
    | some (i,u) => view q = i :: view u ∧ u.cap = q.cap := by
  cases e : q.front with
  | cons i is => simp [pop,e,view]
  | nil =>
    cases r : q.rear.reverse with
    | nil => simp [pop,e,view,List.reverse_eq_nil_iff.mp r]
    | cons i is => simp [pop,e,r,view]

variable {M : Type} [Monoid M] [DecidableEq M]
variable (read : Nat → Option Gate) (seed : Nat → Measure M) (f : Reader.Read)

abbrev run := FrontierRun.run pop pushAll read seed f

theorem agrees (fuel : Nat) (t : Store M) {q : Queue} (h : Good q) :
    let a := Reader.run read seed f fuel t (view q)
    run read seed f fuel t q = (a.1,Reader.visits a.2) := by
  apply FrontierRun.agrees pop pushAll read seed f (fun q xs => Good q ∧ view q = xs)
  · rintro p _ ⟨g,rfl⟩
    have spec := popped p
    cases e : pop p with
    | none => rw [e] at spec; exact spec
    | some pair =>
      obtain ⟨i,u⟩ := pair
      rw [e] at spec
      obtain ⟨v,c⟩ := spec
      refine ⟨view u,v,?_,rfl⟩
      intro j m
      rw [c]
      exact g j (v ▸ List.mem_cons_of_mem i m)
  · rintro p _ ⟨g,rfl⟩
    exact pushed g
  · exact ⟨h,rfl⟩

def beginWith (xs : List Nat) : Queue := ⟨xs,[],xs.getLast?.getD 0⟩

@[simp] theorem begin_view (xs : List Nat) : view (beginWith xs) = xs := by
  simp [view,beginWith]

theorem begin_good {xs : List Nat} (h : Sorted xs) : Good (beginWith xs) := by
  intro i m
  rw [begin_view] at m
  change i ≤ xs.getLast?.getD 0
  induction xs generalizing i with
  | nil => cases m
  | cons x xs ih =>
    cases xs with
    | nil => simp_all
    | cons y ys =>
      obtain ⟨lt,tail⟩ := List.pairwise_cons.mp h
      rcases List.mem_cons.mp m with rfl | hit
      · have tt := lt y List.mem_cons_self
        have := ih tail y List.mem_cons_self
        simpa using (le_trans (Nat.le_of_lt tt) this)
      · simpa using ih tail i hit

theorem transfer (fuel : Nat) (t : Store M) {xs : List Nat} (h : Sorted xs) :
    let a := Reader.run read seed f fuel t xs
    run read seed f fuel t (beginWith xs) = (a.1,Reader.visits a.2) := by
  simpa only [begin_view] using agrees read seed f fuel t (begin_good h)

/-- For a directory agreeing with a ranked graph, a popped gate
can never be visited again. Even a truncated run has strictly increasing visits. -/
theorem ordered {g : Graph} (hg : Ranked g) (matchUsers : MatchesUsers f (directory g))
    (fuel : Nat) (t : Store M) {xs : List Nat} (h : Sorted xs) :
    Sorted ((run read seed f fuel t (beginWith xs)).2.map Prod.fst) := by
  rw [transfer read seed f fuel t h]
  suffices ∀ b, (∀ i ∈ xs, b ≤ i) →
      let ys := (Reader.visits (Reader.run read seed f fuel t xs).2).map Prod.fst
      Sorted ys ∧ ∀ i ∈ ys, b ≤ i from (this 0 (by simp)).1
  induction fuel generalizing xs t with
  | zero => exact fun _ _ => ⟨List.Pairwise.nil,by simp [Reader.run,Reader.visits]⟩
  | succ k ih =>
    intro b lower
    cases xs with
    | nil => exact ⟨List.Pairwise.nil,by simp [Reader.run,Reader.visits]⟩
    | cons i is =>
      obtain ⟨lt,s⟩ := List.pairwise_cons.mp h
      have step (active) : Sorted (Reader.signal f i is active).1 ∧
          ∀ j ∈ (Reader.signal f i is active).1, i+1 ≤ j := by
        cases active with
        | false => exact ⟨s,lt⟩
        | true =>
          refine ⟨Sorted.notify s _,fun j m => ?_⟩
          rcases (mem_notify j is (f (i+2))).mp m with hit|hit
          · have := hg.exact.later hg ((matchUsers _ _).mp hit)
            omega
          · exact lt j hit
      let a := updateAt read seed t i
      obtain ⟨so,lo⟩ := step a.2
      obtain ⟨ord,after⟩ := ih a.1 so (i+1) lo
      simp only [Reader.run,Reader.visits,List.map_cons]
      refine ⟨List.pairwise_cons.mpr ⟨after,ord⟩,?_⟩
      intro j mem
      have low := lower i List.mem_cons_self
      rcases List.mem_cons.mp mem with rfl|m
      · exact low
      · exact low.trans ((Nat.le_succ i).trans (after _ m))

end Pending
end Applications.Parallel.PrefixDAG.Sparse
