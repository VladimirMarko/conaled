import Applications.Incremental.Reach.Scan

/-! Mark on push. Every pop consumes one unit of capacity even if
it finds no new vertex. Capacity is proof data only. -/
namespace Incremental.Reach
open Dijkstra.Store Relation Incremental.Growth
variable {n : Nat}

structure Work (n : Nat) where
  seen : Marks n
  stack : List (Vertex n)

def push (w : Work n) (i : Vertex n) : Work n :=
  if lookup w.seen i then w else ⟨flag w.seen i,i::w.stack⟩

noncomputable def capacity (w : Work n) := n - (marked w.seen).ncard + w.stack.length

theorem push_capacity (w : Work n) (i : Vertex n) :
    capacity (push w i) = capacity w := by
  unfold push
  split
  · rfl
  · rename_i h
    have e := card_flag (v := w.seen) (j := i) h
    have b := card_le (flag w.seen i)
    simp only [capacity,List.length_cons]
    omega

theorem push_marked (w : Work n) (i j : Vertex n) :
    j ∈ marked (push w i).seen ↔ j = i ∨ j ∈ marked w.seen := by
  unfold push
  split
  · rename_i h
    have : i ∈ marked w.seen := h
    grind
  · exact mem_flag _ _ _

def Pending (w : Work n) := ∀ i ∈ w.stack, i ∈ marked w.seen

theorem push_pending {w : Work n} (h : Pending w) (i : Vertex n) :
    Pending (push w i) := by
  intro j hj
  rw [push_marked]
  unfold push at hj
  split at hj
  · exact .inr (h j hj)
  · exact (List.mem_cons.mp hj).imp_right (h j)

theorem push_prior (w : Work n) (i j : Vertex n) (hj : j ∈ marked (push w i).seen)
    (out : j ∉ (push w i).stack) :
    j ∈ marked w.seen ∧ j ∉ w.stack := by
  unfold push at *
  split at hj <;> rename_i e <;> simp [e,mem_flag] at hj out <;> grind

def expand : List (Vertex n) → Work n → Work n × Nat
  | [],w => (w,0)
  | i::row,w =>
    let z := expand row (push w i)
    (z.1,z.2+1)

structure Expanded (row : List (Vertex n)) (w z : Work n) : Prop where
  marked_iff : ∀ j, j ∈ marked z.seen ↔ j ∈ row ∨ j ∈ marked w.seen
  prior : ∀ j ∈ marked z.seen, j ∉ z.stack → j ∈ marked w.seen ∧ j ∉ w.stack
  pending : Pending w → Pending z
  bound : capacity z = capacity w

theorem expand_spec (row : List (Vertex n)) (w : Work n) :
    Expanded row w (expand row w).1 ∧ (expand row w).2 = row.length := by
  induction row generalizing w with
  | nil =>
    exact ⟨⟨by simp [expand],fun _ a b => ⟨a,b⟩,id,rfl⟩,rfl⟩
  | cons i row ih =>
    obtain ⟨e,len⟩ := ih (push w i)
    refine ⟨⟨?_,?_,fun h => e.pending (push_pending h i),e.bound.trans (push_capacity w i)⟩,
      congrArg Nat.succ len⟩
    · intro j
      simp only [expand,e.marked_iff,push_marked,List.mem_cons]; tauto
    · intro j a b
      exact push_prior w i j (e.prior j a b).1 (e.prior j a b).2

def drain (g : Rows n) : Nat → Work n → Round (Marks n) Traffic
  | 0,w => ⟨w.seen,0,0⟩
  | _+1,⟨v,[]⟩ => ⟨v,0,0⟩
  | fuel+1,⟨v,i::q⟩ =>
    let z := expand (lookup g i) ⟨v,q⟩
    let r := drain g fuel z.1
    ⟨r.answer,r.work.active+1,r.work.edges+z.2⟩

structure Valid (s : Vertex n) (e : Edges n) (w : Work n) : Prop where
  root : s ∈ marked w.seen
  sound : marked w.seen ≤ paths s e
  pending : Pending w
  closed : ∀ i ∈ marked w.seen, i ∉ w.stack → ∀ j, e i j → j ∈ marked w.seen

theorem finish {s : Vertex n} {e : Edges n} {v : Marks n}
    (h : Valid s e ⟨v,[]⟩) : marked v = paths s e := by
  refine le_antisymm h.sound (paths_le ?_)
  intro j hj
  rcases hj with rfl|⟨i,hi,he⟩
  · exact h.root
  · exact h.closed i hi (by simp) j he

theorem pop {s i : Vertex n} {g : Rows n} {v : Marks n} {q : List (Vertex n)}
    (h : Valid s (edges g) ⟨v,i::q⟩) :
    Valid s (edges g) (expand (lookup g i) ⟨v,q⟩).1 := by
  have a := (expand_spec (lookup g i) ⟨v,q⟩).1
  refine ⟨(a.marked_iff _).mpr (.inr h.root),?_,?_,?_⟩
  · intro j hj
    rcases (a.marked_iff j).mp hj with he | old
    · exact ReflTransGen.tail (h.sound (h.pending i (by simp))) he
    · exact h.sound old
  · exact a.pending (fun j hj => h.pending j (List.mem_cons_of_mem _ hj))
  · intro j hj out k hk
    obtain ⟨old,away⟩ := a.prior j hj out
    apply (a.marked_iff k).mpr
    by_cases eq : j = i
    · subst j; exact .inl hk
    · exact .inr (h.closed j old (fun mem => (List.mem_cons.mp mem).elim eq away) k hk)

theorem drain_spec {s : Vertex n} {g : Rows n} (fuel : Nat) (w : Work n)
    (h : Valid s (edges g) w) (enough : capacity w ≤ fuel) :
    let r := drain g fuel w
    marked r.answer = paths s (edges g) ∧
    r.work.active + (marked w.seen).ncard = (paths s (edges g)).ncard + w.stack.length := by
  induction fuel generalizing w with
  | zero =>
    obtain ⟨v,q⟩ := w
    simp only [capacity] at enough
    have eq : q.length = 0 := by omega
    obtain rfl := List.eq_nil_of_length_eq_zero eq
    simp [drain,finish h]
  | succ k ih =>
    obtain ⟨v,_|⟨i,q⟩⟩ := w
    · simp [drain,finish h]
    · let z := expand (lookup g i) ⟨v,q⟩
      have cap : capacity z.1 = capacity ⟨v,q⟩ := (expand_spec _ _).1.bound
      have len : capacity z.1 ≤ k := by
        rw [cap]
        simp only [capacity,List.length_cons] at enough ⊢
        omega
      obtain ⟨e,c⟩ := ih z.1 (pop h) len
      refine ⟨e,?_⟩
      change (drain g k z.1).work.active + 1 + (marked v).ncard =
        (paths s (edges g)).ncard + (i::q).length
      have := card_le z.1.seen
      have := card_le v
      simp only [capacity,List.length_cons] at cap ⊢
      omega

def restart (s : Vertex n) (g : Rows n) :=
  drain g n (push ⟨clear n,[]⟩ s)

theorem restart_eq (s : Vertex n) (g : Rows n) :
    marked (restart s g).answer = paths s (edges g) ∧
    (restart s g).work.active = (paths s (edges g)).ncard := by
  let w := push ⟨clear n,[]⟩ s
  have seen : marked w.seen = {s} := by
    ext i; simp [w,push_marked,marked_clear]
  have hw : Valid s (edges g) w := by
    refine ⟨by simp [seen],?_,push_pending (by simp [Pending]) _,?_⟩
    · rw [seen]; exact Set.singleton_subset_iff.mpr .refl
    · intro i hi out
      simp [seen] at hi
      simp [w,push,clear,lookup,hi] at out
  obtain ⟨e,c⟩ := drain_spec n w hw (by rw [push_capacity]; simp [capacity])
  rw [seen] at c
  exact ⟨e,by simpa [restart,w,push,lookup,clear] using c⟩

def seed (v : Marks n) (a : Edit n) :=
  if lookup v a.src then push ⟨v,[]⟩ a.dst else ⟨v,[]⟩

theorem seed_spec {s : Vertex n} {e : Edges n} {v : Marks n} {a : Edit n}
    (h : marked v = paths s e) (add : a.present = true) :
    Valid s (revise e a) (seed v a) ∧ capacity (seed v a) = n - (marked v).ncard := by
  have inc : marked v ≤ paths s (revise e a) := h.le.trans (paths_mono s (insert_le e add))
  have tail : a.src ∈ paths s e ↔ lookup v a.src = true := by rw [← h]; rfl
  have below (i : Vertex n) : i ∈ marked (seed v a).seen ↔
      i ∈ marked v ∨ a.src ∈ paths s e ∧ i = a.dst := by
    unfold seed
    rw [tail]
    split <;> rename_i hit <;> simp [push_marked,hit,or_comm]
  have start : Pending (⟨v,[]⟩ : Work n) := by simp [Pending]
  refine ⟨⟨(below s).mpr (.inl (h.ge .refl)),?_,?_,?_⟩,?_⟩
  · intro i hi
    rcases (below i).mp hi with old|⟨u,rfl⟩
    · exact inc old
    · exact ReflTransGen.tail (inc (h.ge u)) (by simp [revise,add])
  · unfold seed; split
    · exact push_pending start _
    · exact start
  · intro i hi out j he
    have old : i ∈ paths s e := by
      apply h.le
      unfold seed at hi out
      split at hi <;> rename_i hit <;> simp only [hit,ite_true,Bool.false_eq_true,ite_false] at out
      · exact (push_prior _ _ _ hi out).1
      · exact hi
    apply (below j).mpr
    unfold revise at he
    split at he
    · rename_i eq
      exact .inr ⟨eq.1 ▸ old,eq.2⟩
    · exact .inl (h.ge (ReflTransGen.tail old he))
  · unfold seed; split
    · rw [push_capacity]; rfl
    · rfl

theorem drain_seed {s : Vertex n} {e : Edges n} {v : Marks n} {a : Edit n}
    {g : Rows n} (hg : edges g = revise e a)
    (h : marked v = paths s e) (add : a.present = true) :
    let z := drain g n (seed v a)
    marked z.answer = paths s (edges g) ∧
      z.work.active + (marked v).ncard = (paths s (edges g)).ncard := by
  obtain ⟨good,c⟩ := seed_spec h add
  rw [← hg] at good
  obtain ⟨eq,k⟩ := drain_spec n _ good (c.le.trans (Nat.sub_le _ _))
  have := card_le v
  have := card_le (seed v a).seen
  unfold capacity at c
  exact ⟨eq,by omega⟩

end Incremental.Reach
