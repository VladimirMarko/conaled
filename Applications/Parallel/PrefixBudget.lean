import Applications.Parallel.PrefixAdaptive

/-! Spend a finite credit on measured slow insertions before permanently
converting the sorted rear to a split queue with cached minimum. -/

namespace Applications.Parallel.PrefixDAG.Sparse.Budget

/-- Zero on the fast path. A fallback spends one plus its actual
insertion comparisons, even when the queue has become empty. -/
def charged (x : Nat) (q : Pending.Queue) : Pending.Queue × Nat :=
  match q.front with
  | i::_ => if x ≤ i then (if x = i then q else {q with front := x :: q.front},0)
            else extend x q
  | [] => extend x q
where
  extend (x : Nat) (q : Pending.Queue) : Pending.Queue × Nat :=
    if q.cap < x then (⟨q.front,x::q.rear,x⟩,0)
    else
      let result := enqueue x (Pending.materialize q)
      (⟨result.1,[],q.cap⟩,result.2+1)

theorem forget (x : Nat) (q : Pending.Queue) : (charged x q).1 = Pending.add x q := by
  cases e : q.front <;> simp only [charged,Pending.add,charged.extend,Pending.add.extend,e]
    <;> split_ifs <;> rfl

inductive Clock where
  | work
  | calls

structure Queue where
  body : Adaptive.Queue
  left : Nat

def after (r : Pending.Queue) (k : Nat) : Queue :=
  if k = 0 then ⟨.tree (Adaptive.converted r),0⟩ else ⟨.rear r,k⟩

def add (clock : Clock) (x : Nat) (s : Queue) : Queue :=
  match s.body with
  | .tree t => ⟨.tree (Cached.add x t),0⟩
  | .rear r =>
    let p := charged x r
    let d := match clock with | .work => p.2 | .calls => 1
    after p.1 (s.left-d)

def Matches (s : Queue) (xs : List Nat) := Adaptive.Matches s.body xs

theorem after_ok {r : Pending.Queue} {xs : List Nat}
    (h : Adaptive.Matches (.rear r) xs) (k : Nat) : Matches (after r k) xs := by
  obtain ⟨g,rfl,s⟩ := h
  unfold after
  split
  · exact Adaptive.convert r s
  · exact ⟨g,rfl,s⟩

variable (clock : Clock)

theorem added {s : Queue} {xs : List Nat} (h : Matches s xs) (x : Nat) :
    Matches (add clock x s) (enqueue x xs).1 := by
  unfold Matches at h
  rw [add]
  cases e : s.body with
  | tree t =>
    rw [e] at h
    exact Cached.added (q:=t) h x
  | rear r =>
    rw [e] at h
    obtain ⟨g,rfl,u⟩ := h
    apply after_ok
    rw [forget]
    exact ⟨Pending.good_add x g,Pending.added x g,u.enqueue x⟩

def push (s : Queue) (l : List Nat) := l.foldl (fun a x => add clock x a) s

theorem pushed {s : Queue} {xs : List Nat} (h : Matches s xs) (l : List Nat) :
    Matches (push clock s l) (notify xs l).1 := by
  induction l generalizing s xs with
  | nil => exact h
  | cons x xs ih => exact ih (added clock h x)

def pop (s : Queue) := (Adaptive.pop s.body).map fun p => (p.1,(⟨p.2,s.left⟩ : Queue))

theorem popped {s : Queue} {xs : List Nat} (h : Matches s xs) :
    match pop s with
    | none => xs = []
    | some (i,u) => ∃ ys, xs = i::ys ∧ Matches u ys := by
  have g := Adaptive.popped h
  cases e : Adaptive.pop s.body with
  | none => rw [e] at g;rw [pop,e];exact g
  | some p => obtain ⟨i,u⟩ := p; rw [e] at g;rw [pop,e];exact g

def start (k : Nat) (xs : List Nat) : Queue :=
  if k = 0 then ⟨Adaptive.immediate xs,0⟩ else ⟨Adaptive.start xs,k⟩

theorem correct {M : Type} [Monoid M] [DecidableEq M]
    (read : Nat → Option Gate) (seed : Nat → Measure M) (f : Reader.Read)
    (fuel : Nat) (t : Store M) (k : Nat) {xs : List Nat} (h : Sorted xs) :
    let a := Reader.run read seed f fuel t xs
    FrontierRun.run pop (push clock) read seed f fuel t (start k xs) =
      (a.1,Reader.visits a.2) := by
  apply FrontierRun.agrees _ _ _ _ _ Matches (by
    intro s xs ok
    have p := popped ok
    cases e : pop s <;> rw [e] at p <;> exact p) (@pushed clock)
  unfold start
  split
  · exact ⟨by simp [Split.beginWith],h,h,fun _ => by simp [Split.Has,Split.beginWith]⟩
  · exact ⟨Pending.begin_good h,Pending.begin_view _,h⟩

end Applications.Parallel.PrefixDAG.Sparse.Budget
