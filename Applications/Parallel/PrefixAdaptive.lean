import Applications.Parallel.PrefixSplit

/-! Keep the ordered rear while its fast path applies. On the first fallback,
materialize once and retain later arrivals in a tree with its minimum. -/

namespace Applications.Parallel.PrefixDAG.Sparse

namespace Cached

structure Queue where
  body : Split.Queue
  low : Option Nat

def Matches (q : Queue) (xs : List Nat) :=
  q.low = q.body.later.minKey? ∧ Split.Matches q.body xs

def add (x : Nat) (q : Queue) : Queue :=
  if q.body.front.head? = some x then q
  else ⟨{q.body with later := q.body.later.insert x ()},
    some (q.low.elim x fun y => if (compare x y).isLE then x else y)⟩

theorem added {q : Queue} {xs : List Nat} (h : Matches q xs) (x : Nat) :
    Matches (add x q) (enqueue x xs).1 := by
  have e := Split.added h.2 x
  unfold add
  split <;> rename_i b <;> simp only [Split.add,b,ite_true,ite_false] at e
  · exact ⟨h.1,e⟩
  · exact ⟨by simp [h.1,Std.TreeMap.minKey?_insert],e⟩

def pop (q : Queue) : Option (Nat × Queue) :=
  match Split.popUsing q.body q.low with
  | none => none
  | some (x,u) => some (x,⟨u,if q.low = some x then u.later.minKey? else q.low⟩)

theorem kept (q : Split.Queue) {x : Nat} {u : Split.Queue}
    (e : Split.pop q = some (x,u)) (h : q.later.minKey? ≠ some x) :
    u.later = q.later := by
  unfold Split.pop Split.popUsing at e
  split at e <;> first | contradiction | (split at e <;> grind) | grind

theorem popped {q : Queue} {xs : List Nat} (h : Matches q xs) :
    match pop q with
    | none => xs = []
    | some (x,u) => ∃ ys, xs = x::ys ∧ Matches u ys := by
  have spec := Split.popped h.2
  have same : Split.popUsing q.body q.low = Split.pop q.body := by rw [h.1]; rfl
  simp only [pop,same]
  cases e : Split.pop q.body with
  | none => rw [e] at spec; exact spec
  | some p =>
    obtain ⟨x,u⟩ := p
    rw [e] at spec
    obtain ⟨ys,j,m⟩ := spec
    refine ⟨ys,j,?_,m⟩
    simp only [h.1]
    split
    · rfl
    next a => rw [kept _ e a]

end Cached

namespace Adaptive

inductive Queue where
  | rear (q : Pending.Queue)
  | tree (q : Cached.Queue)

def Matches : Queue → List Nat → Prop
  | .rear q,xs => Pending.Good q ∧ Pending.view q = xs ∧ Sorted xs
  | .tree q,xs => Cached.Matches q xs

def converted (q : Pending.Queue) : Cached.Queue :=
  ⟨Split.beginWith (Pending.materialize q),none⟩

theorem convert (q : Pending.Queue) (h : Sorted (Pending.view q)) :
    Cached.Matches (converted q) (Pending.view q) := by
  rw [converted,Pending.materialize_eq]
  exact ⟨by simp [Split.beginWith],h,h,fun _ => by simp [Split.Has,Split.beginWith]⟩

def switches (x : Nat) (q : Pending.Queue) :=
  decide (x ≤ q.cap) && !(q.front.head?.any (x ≤ ·))

def add (x : Nat) : Queue → Queue
  | .rear q => if switches x q then .tree (Cached.add x (converted q))
               else .rear (Pending.add x q)
  | .tree q => .tree (Cached.add x q)

theorem added {q : Queue} {xs : List Nat} (h : Matches q xs) (x : Nat) :
    Matches (add x q) (enqueue x xs).1 := by
  cases q with
  | tree t => exact Cached.added h x
  | rear r =>
    obtain ⟨g,rfl,s⟩ := h
    rw [add]
    split
    · exact Cached.added (convert _ s) _
    · exact ⟨Pending.good_add _ g,Pending.added _ g,s.enqueue _⟩

def pop : Queue → Option (Nat × Queue)
  | .rear q => (Pending.pop q).map fun p => (p.1,.rear p.2)
  | .tree q => (Cached.pop q).map fun p => (p.1,.tree p.2)

theorem popped {q : Queue} {xs : List Nat} (h : Matches q xs) :
    match pop q with
    | none => xs = []
    | some (x,u) => ∃ ys, xs = x::ys ∧ Matches u ys := by
  cases q with
  | tree t =>
    have a := Cached.popped (q:=t) (xs:=xs) h
    rw [pop]
    cases e : Cached.pop t with
    | none => rw [e] at a;exact a
    | some pair => obtain ⟨i,u⟩ := pair;rw [e] at a;exact a
  | rear r =>
    obtain ⟨g,rfl,s⟩ := h
    have a := Pending.popped r
    rw [pop]
    cases e : Pending.pop r with
    | none => rw [e] at a;exact a
    | some pair =>
      obtain ⟨i,u⟩ := pair
      rw [e] at a
      obtain ⟨v,c⟩ := a
      rw [v] at s
      refine ⟨Pending.view u,v,?_,rfl,(List.pairwise_cons.mp s).2⟩
      intro j m
      rw [c]
      exact g _ (v ▸ List.mem_cons_of_mem i m)

def pushAll (q : Queue) (xs : List Nat) := xs.foldl (fun u x => add x u) q

theorem pushed {q : Queue} {xs : List Nat} (h : Matches q xs) (ys : List Nat) :
    Matches (pushAll q ys) (notify xs ys).1 := by
  induction ys generalizing q xs with
  | nil => exact h
  | cons y ys ih => exact ih (added h y)

def start (xs : List Nat) := Queue.rear (Pending.beginWith xs)

variable {M : Type} [Monoid M] [DecidableEq M]
variable (read : Nat → Option Gate) (seed : Nat → Measure M) (f : Reader.Read)
abbrev run := FrontierRun.run pop pushAll read seed f

theorem agrees (fuel : Nat) (t : Store M) {xs : List Nat} {q : Queue} (h : Matches q xs) :
    let a := Reader.run read seed f fuel t xs
    run read seed f fuel t q = (a.1,Reader.visits a.2) :=
  FrontierRun.agrees pop pushAll read seed f Matches (by
    intro q xs ok
    have a := popped ok
    cases hq : pop q <;> rw [hq] at a <;> exact a) (@pushed) fuel t h

theorem transfer (fuel : Nat) (t : Store M) {xs : List Nat} (h : Sorted xs) :
    let a := Reader.run read seed f fuel t xs
    run read seed f fuel t (start xs) = (a.1,Reader.visits a.2) :=
  agrees _ _ _ _ _ (q := start xs) (xs := xs)
    ⟨Pending.begin_good h,Pending.begin_view _,h⟩

def immediate (xs : List Nat) := Queue.tree ⟨Split.beginWith xs,none⟩

theorem cached (fuel : Nat) (t : Store M) {xs : List Nat} (h : Sorted xs) :
    let a := Reader.run read seed f fuel t xs
    run read seed f fuel t (immediate xs) = (a.1,Reader.visits a.2) :=
  agrees _ _ _ _ _ (q := immediate xs) (xs := xs)
    ⟨by simp [Split.beginWith],h,h,fun _ => by simp [Split.Has,Split.beginWith]⟩

end Adaptive
end Applications.Parallel.PrefixDAG.Sparse
