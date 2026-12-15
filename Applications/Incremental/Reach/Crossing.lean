import Applications.Incremental.Reach.Discovery

/-! Only intact paths may justify a crossing into the detached part.
Propagate from the new marks and count restored vertices. -/
namespace Incremental.Reach
open Dijkstra.Store Relation
variable {n : Nat}
variable {s : Vertex n} {e : Edges n} {f : Forest n}

def edgeSeed (v : Marks n) (p : Vertex n × Vertex n) (z : Agenda n) : Agenda n :=
  if lookup v p.1 then Agenda.add p.1 p.2 z else z

def enter (v : Marks n) : List (Vertex n × Vertex n) → Agenda n → Agenda n
  | [], z => z
  | p::xs,z => enter v xs (edgeSeed v p z)

theorem enter_spec (v : Marks n) (xs : List (Vertex n × Vertex n)) (z : Agenda n)
    (h : Rooted s e z.forest) (le : marked v ≤ marked z.forest.seen)
    (ed : chosen xs ≤ e) :
    let y := enter v xs z
    Rooted s e y.forest ∧
    (∀ i, i ∈ marked y.forest.seen ↔ i ∈ marked z.forest.seen ∨
      ∃ u ∈ marked v, chosen xs u i) ∧
    (∀ i ∈ marked y.forest.seen, i ∉ y.todo → i ∈ marked z.forest.seen ∧ i ∉ z.todo) ∧
    (Pending z.forget → Pending y.forget) ∧ capacity y.forget = capacity z.forget := by
  induction xs generalizing z with
  | nil => exact ⟨h,by simp [chosen,enter],fun i a b => ⟨a,b⟩,id,rfl⟩
  | cons p xs ih =>
    obtain ⟨u,j⟩ := p
    have tail : chosen xs ≤ e := fun a b hp => ed a b (List.mem_cons_of_mem _ hp)
    have head : e u j := ed u j List.mem_cons_self
    simp only [enter,edgeSeed]
    split
    · rename_i on
      have p : u ∈ marked v := on
      have h' : Rooted s e (Agenda.add u j z).forest := by
        unfold Agenda.add
        split
        · exact h
        · exact .attach h (le p) (by assumption) head
      have added (i) : i ∈ marked (Agenda.add u j z).forest.seen ↔
          i = j ∨ i ∈ marked z.forest.seen := by
        change i ∈ marked (Agenda.add u j z).forget.seen ↔ _
        rw [Agenda.forget_add,push_marked]; rfl
      obtain ⟨r,m,out,pending,bound⟩ := ih _ h'
        (fun i hi => (added i).mpr (.inr (le hi))) tail
      refine ⟨r,?_,?_,?_,?_⟩
      · intro i
        rw [m,added]
        simp only [chosen,List.mem_cons,Prod.mk.injEq]
        grind
      · intro i hi outside
        have a := out i hi outside
        apply push_prior z.forget j i
        rw [← Agenda.forget_add];exact a.1
        rw [← Agenda.forget_add];exact a.2
      · apply pending.comp
        rw [Agenda.forget_add]; exact fun m => push_pending m _
      · rw [bound,Agenda.forget_add,push_capacity]
    · rename_i off
      have p : u ∉ marked v := off
      obtain ⟨r,m,out,pending,bound⟩ := ih _ h le tail
      refine ⟨r,?_,out,pending,bound⟩
      intro i
      rw [m]
      simp only [chosen,List.mem_cons,Prod.mk.injEq]
      grind

def incoming (r : Rows n) (v b : Marks n) :=
  (List.finRange n).flatMap fun j =>
    if lookup v j && !lookup b j then (lookup r j).map (·,j) else []

theorem incoming_iff {r : Rows n} {v b : Marks n} {i j : Vertex n} :
    chosen (incoming r v b) i j ↔ j ∈ marked v ∧ j ∉ marked b ∧ edges r j i := by
  simp only [chosen,incoming,List.mem_flatMap]
  constructor
  · rintro ⟨k,_,mem⟩
    split at mem
    · rename_i guard
      simp at guard mem
      obtain ⟨h,rfl⟩ := mem
      exact ⟨guard.1,by simp [marked,guard.2],h⟩
    · contradiction
  · rintro ⟨seen,out,h⟩
    refine ⟨j,by simp,?_⟩
    simp [marked] at seen out
    simpa [seen,out] using (show i ∈ lookup r j from h)

def selective (s : Vertex n) (g r : Rows n) (t : Forest n) (a : Edit n) :=
  let b := prune s a t.links
  let incomingEdges := incoming r t.seen b.seen
  Agenda.run g n (enter b.seen incomingEdges ⟨b,[]⟩)

/-- Incoming edges can be enumerated in any order with the same membership. -/
theorem recover_spec {g r : Rows n} {a : Edit n} (hg : edges g = revise e a)
    (rev : ∀ i j, edges r j i ↔ edges g i j) (h : Certified s e f) (del : a.present = false)
    (xs : List (Vertex n × Vertex n))
    (mems : chosen xs = chosen (incoming r f.seen (prune s a f.links).seen)) :
    Certified s (edges g) (Agenda.run g n (enter (prune s a f.links).seen xs ⟨prune s a f.links,[]⟩)) ∧
    let b := prune s a f.links
    let z := enter b.seen xs ⟨b,[]⟩
    (drain g n z.forget).work.active + (marked b.seen).ncard =
      (paths s (edges g)).ncard := by
  let b := prune s a f.links
  let z := enter b.seen xs ⟨b,[]⟩
  have hb : Rooted s (edges g) b := by rw [hg]; exact (h.rooted.prune_spec a).1
  have ed : chosen xs ≤ edges g := by
    rw [mems]
    exact fun i j hij => (rev i j).mp (incoming_iff.mp hij).2.2
  obtain ⟨rooted,mem,prior,pending,cap⟩ := enter_spec b.seen xs ⟨b,[]⟩ hb le_rfl ed
  have ok : Valid s (edges g) z.forget := by
    refine ⟨rooted.root_mem,rooted.sound,pending (by simp [Pending,Agenda.forget]),?_⟩
    intro i hi out j link
    have old : i ∈ marked b.seen := (prior i hi out).1
    apply (mem j).mpr
    by_cases present : j ∈ marked b.seen
    · exact .inl present
    · rw [mems]
      refine .inr ⟨i,old,incoming_iff.mpr ⟨?_,present,(rev i j).mpr link⟩⟩
      rw [h.exact_set]
      have route : j ∈ paths s (edges g) := ReflTransGen.tail (hb.sound old) link
      rw [hg] at route
      exact paths_mono _ (delete_le e del) route

  have bound : capacity z.forget = n - (marked b.seen).ncard := by
    unfold z
    rw [cap]
    rfl
  obtain ⟨ans,cost⟩ := drain_spec n _ ok (by rw [bound]; omega)
  refine ⟨⟨Agenda.rooted_run _ _ _ rooted ok.pending,?_⟩,?_⟩
  · rw [Agenda.forget_run]
    exact ans
  · change (drain g n z.forget).work.active + (marked b.seen).ncard = _
    have := card_le z.forget.seen
    have := card_le b.seen
    unfold capacity at bound
    omega

theorem selective_spec {g r : Rows n} {a : Edit n} (hg : edges g = revise e a)
    (rev : ∀ i j, edges r j i ↔ edges g i j) (h : Certified s e f) (del : a.present = false) :
    Certified s (edges g) (selective s g r f a) ∧
    let b := prune s a f.links
    let z := enter b.seen (incoming r f.seen b.seen) ⟨b,[]⟩
    (drain g n z.forget).work.active + (marked b.seen).ncard =
      (paths s (edges g)).ncard :=
  recover_spec hg rev h del _ rfl

/-- For a detached vertex, every surviving route has a crossing from
an intact parent path, possibly followed by several other edges. -/
theorem crossing_iff {g r : Rows n} {a : Edit n} (hg : edges g = revise e a)
    (rev : ∀ i j, edges r j i ↔ edges g i j) (h : Certified s e f) (del : a.present = false)
    (v : Vertex n) (out : v ∉ marked (prune s a f.links).seen) :
    let b := prune s a f.links
    v ∈ marked (selective s g r f a).seen ↔
      ∃ u ∈ marked b.seen, ∃ j, chosen (incoming r f.seen b.seen) u j ∧
        ReflTransGen (edges g) j v := by
  intro b
  rw [(selective_spec hg rev h del).1.exact_set]
  have good : Rooted s (edges g) b := by rw [hg]; exact (h.rooted.prune_spec a).1
  constructor
  · intro p
    change v ∉ marked b.seen at out
    induction p with
    | refl => exact False.elim (out good.root_mem)
    | @tail i j pre last ih =>
      by_cases hi : i ∈ marked b.seen
      · refine ⟨i,hi,j,incoming_iff.mpr ⟨?_,out,(rev i j).mpr last⟩,.refl⟩
        rw [h.exact_set]
        have path : j ∈ paths s (edges g) := ReflTransGen.tail pre last
        rw [hg] at path
        exact paths_mono _ (delete_le _ del) path
      · obtain ⟨u,hu,k,cross,rest⟩ := ih hi
        exact ⟨u,hu,k,cross,rest.tail last⟩
  · rintro ⟨i,hi,j,mem,rest⟩
    exact (ReflTransGen.tail (good.sound hi) ((rev i j).mp (incoming_iff.mp mem).2.2)).trans rest

end Incremental.Reach
