import Applications.Parallel.PrefixPropagation

/-! Precompute three schedules by following all reverse edges, or
discover only the work downstream of changed values on each edit. -/
namespace Applications.Parallel.PrefixDAG.Sparse
open Search Slots

def pending (d : Users) (x y : Bool) :=
  notify [] ((if x then PositiveTrie.get d 0 else []) ++
    (if y then PositiveTrie.get d 1 else []))

theorem mem_pending (d : Users) (x y : Bool) (i : Nat) :
    i ∈ (pending d x y).1 ↔
    (x ∧ i ∈ PositiveTrie.get d 0) ∨ (y ∧ i ∈ PositiveTrie.get d 1) := by
  cases x <;> cases y <;> simp [pending,mem_notify]

variable {M : Type} [Monoid M] [DecidableEq M] {g : Graph} {d : Users}
  {t : Store M} {a b : Measure M} (x y : Measure M)

def changed (u v : Measure M) := decide (¬ Same u v)

theorem Fixed.ready (h : Fixed (seeds a b) t g) (hg : Ranked g) (hd : Exact g d) :
    Ready g (seeds x y) g.size t (pending d (changed a x) (changed b y)).1 := by
  refine ⟨Sorted.notify (q := []) (by simp [Sorted]) _,?_,?_⟩
  · intro i hi
    rcases (mem_pending ..).mp hi with m|m <;>
      exact ⟨(hd.later hg m.2).2,Nat.le_add_left ..⟩
  · intro i c e miss
    rw [mem_pending] at miss
    have aux (p : Port c.rank) (hp : ∀ k, source p = some k → Uses c k) :
        value (seeds a b) t p = value (seeds x y) t p := by
      cases p with
      | gate | one => rfl
      | input j =>
        simp only [value,seeds]
        split
        · next eq =>
          by_cases same : Same a x
          · exact same.eq
          · exact (miss (.inl ⟨by simp [changed,same],
              (hd 0 i).mpr ⟨_,e,hp 0 (by simp [source,eq])⟩⟩)).elim
        · next ne =>
          by_cases same : Same b y
          · exact same.eq
          · exact (miss (.inr ⟨by simp [changed,same],
              (hd 1 i).mpr ⟨_,e,hp 1 (by simp [source,ne])⟩⟩)).elim
    rw [h e]
    exact congrArg₂ combine (aux c.left (fun _ h => .inl h)) (aux c.right (fun _ h => .inr h))

/-- No binding or old values enter schedule preparation. -/
def order (d : Users) : Nat → List Nat → List Nat × Nat
  | 0, _ | _, [] => ([],0)
  | fuel+1, i :: q =>
    let z := wake d i q true
    let r := order d fuel z.1
    (i :: r.1,z.2+r.2)

def play (g : Graph) (seed : Nat → Measure M) :
    List Nat → Store M → Store M × List Event
  | [], t => (t,[])
  | i :: is, t =>
    let u := update g seed t i
    let r := play g seed is u.1
    (r.1,⟨i,u.2,0⟩ :: r.2)

theorem play_eq (g : Graph) (seed : Nat → Measure M) (d : Users)
    (fuel : Nat) (q : List Nat) (t : Store M) :
    let u := play g seed (order d fuel q).1 t
    let v := run g seed d true fuel t q
    u.1 = v.1 ∧ u.2.length = v.2.length := by
  induction fuel generalizing q t with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    cases q with
    | nil => exact ⟨rfl,rfl⟩
    | cons i is =>
      simp only [order,play,run,runAt,List.length_cons]
      have eq := ih (wake d i is true).1 (update g seed t i).1
      exact ⟨eq.1,congrArg Nat.succ eq.2⟩

structure Schedule where
  gates : List Nat
  comparisons : Nat

def plan (d : Users) (n : Nat) (left right : Bool) : Schedule :=
  let q := pending d left right
  let z := order d n q.1
  ⟨z.1,q.2+z.2⟩

inductive Policy where
  | dynamic (users : Users)
  | static (left right both : Schedule)

def schedules (g : Graph) :=
  let d := directory g
  Policy.static (plan d g.size true false) (plan d g.size false true)
    (plan d g.size true true)

/-- Dynamic policies need exactly the consumer relation. The order
of neighbors and multiplicity may affect work. -/
def Valid (g : Graph) (p : Policy) :=
  (∃ d, p = .dynamic d ∧ Exact g d) ∨ p = schedules g

theorem Ranked.dynamic (h : Ranked g) : Valid g (.dynamic (directory g)) :=
  .inl ⟨_,rfl,h.exact⟩

def repair (g : Graph) (p : Policy) (a b x y : Measure M) (t : Store M) :=
  let l := changed a x
  let r := changed b y
  let seed := seeds x y
  match p with
  | .dynamic users =>
    let q := pending users l r
    (run g seed users false g.size t q.1,q.2)
  | .static left right both =>
    let ids := if l then (if r then both.gates else left.gates)
      else (if r then right.gates else [])
    (play g seed ids t,0)

theorem Fixed.repair {p : Policy} (h : Fixed (seeds a b) t g) (hg : Ranked g)
    (hp : Valid g p) :
    let u := (Sparse.repair g p a b x y t).1
    Fixed (seeds x y) u.1 g ∧ u.2.length ≤ g.size := by
  rcases hp with ⟨d,rfl,hd⟩|rfl
  · exact (h.ready x y hg hd).finish hg hd false
  · have stat := (h.ready x y hg hg.exact).finish hg hg.exact true
    have eq := play_eq g (seeds x y) (directory g) g.size
      (pending (directory g) (changed a x) (changed b y)).1 t
    dsimp only at stat eq ⊢
    rw [← eq.1,← eq.2] at stat
    cases hl : changed a x <;> cases hr : changed b y <;>
      simp only [Sparse.repair,schedules,hl,hr,plan,ite_false,ite_true,Bool.false_eq_true] at stat ⊢
    · simp only [pending,Bool.false_eq_true,ite_false,List.nil_append,notify] at stat
      have nil (n : Nat) : order (directory g) n [] = ([],0) := by cases n <;> rfl
      rw [nil] at stat
      exact stat
    all_goals exact stat

end Applications.Parallel.PrefixDAG.Sparse
