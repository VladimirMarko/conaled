import Applications.Incremental.Reach.Stack

/-! The list of vertices expanded by insertion repair is a proof
model. The executable drain retains counters alone. -/
namespace Incremental.Reach
open Dijkstra.Store Relation
variable {n : Nat}

def visits (g : Rows n) : Nat → Work n → List (Vertex n)
  | 0,_ => []
  | _+1,⟨_,[]⟩ => []
  | fuel+1,⟨v,i::q⟩ => i :: visits g fuel (expand (lookup g i) ⟨v,q⟩).1

theorem visits_cost (g : Rows n) (fuel : Nat) (w : Work n) :
    (drain g fuel w).work.active = (visits g fuel w).length ∧
      (drain g fuel w).work.edges = ((visits g fuel w).map fun i => (lookup g i).length).sum := by
  induction fuel generalizing w with
  | zero => simp [drain,visits]
  | succ k ih =>
    obtain ⟨v,_|⟨i,q⟩⟩ := w
    · simp [drain,visits]
    · simp [drain,visits,(ih _).1,(ih _).2,(expand_spec _ _).2,add_comm]

theorem covers (g : Rows n) (fuel : Nat) (w : Work n) (b : capacity w ≤ fuel)
    (j : Vertex n) (h : j ∈ marked (drain g fuel w).answer)
    (outside : j ∉ visits g fuel w) : j ∈ marked w.seen ∧ j ∉ w.stack := by
  induction fuel generalizing w with
  | zero =>
    have e : w.stack = [] := List.eq_nil_of_length_eq_zero (by unfold capacity at b; omega)
    exact ⟨h,by simp [e]⟩
  | succ k ih =>
    obtain ⟨v,_|⟨i,q⟩⟩ := w
    · exact ⟨h,by simp⟩
    · have ex := (expand_spec (lookup g i) (⟨v,q⟩ : Work n)).1
      have cap : capacity (expand (lookup g i) ⟨v,q⟩).1 ≤ k := by
        rw [ex.bound]
        simp only [capacity,List.length_cons] at b ⊢
        omega
      simp only [visits,List.mem_cons,not_or] at outside
      obtain ⟨a,z⟩ := ih _ cap h outside.2
      obtain ⟨x,y⟩ := ex.prior j a z
      exact ⟨x,fun h => (List.mem_cons.mp h).elim outside.1 y⟩

theorem visits_exact {s : Vertex n} {e : Edges n} {v : Marks n} {a : Edit n}
    {g : Rows n} (hg : edges g = revise e a)
    (h : marked v = paths s e) (add : a.present = true) :
    let vs := visits g n (seed v a)
    vs.Nodup ∧ ∀ i, i ∈ vs ↔ i ∈ paths s (edges g) \ marked v := by
  let vs := visits g n (seed v a)
  let d := paths s (edges g) \ marked v
  have inc : marked v ⊆ paths s (edges g) := by
    rw [hg,h]
    exact paths_mono s (insert_le e add)
  obtain ⟨eq,c⟩ := drain_seed hg h add
  rw [(visits_cost _ _ _).1] at c
  have len : vs.length = d.ncard :=
    Nat.add_right_cancel (c.trans (Set.ncard_sdiff_add_ncard_of_subset inc).symm)
  have sub : d ⊆ (↑vs.toFinset : Set _) := by
    intro i hi
    apply List.mem_toFinset.mpr
    by_contra away
    have ok := (seed_spec h add).2.le.trans (Nat.sub_le _ _)
    have hit := covers g n _ ok i (eq.ge hi.1) away
    unfold seed at hit
    split at hit
    · exact hi.2 (push_prior _ _ _ hit.1 hit.2).1
    · exact hi.2 hit.1
  have back : (↑vs.toFinset : Set _) = d :=
    (Set.eq_of_subset_of_ncard_le sub (by
      rw [Set.ncard_coe_finset,← len]
      exact vs.toFinset_card_le)).symm
  have cc : vs.toFinset.card = vs.length := by rw [← Set.ncard_coe_finset,back,len]
  have nd : (vs : Multiset (Vertex n)).Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup.mp cc
  exact ⟨nd,fun i => List.mem_toFinset.symm.trans (Set.ext_iff.mp back i)⟩

theorem visits_restart (s : Vertex n) (g : Rows n) (i : Vertex n)
    (h : i ∈ paths s (edges g)) :
    i ∈ visits g n (push ⟨clear n,[]⟩ s) := by
  by_contra no
  have cap : capacity (push (⟨clear n,[]⟩ : Work n) s) ≤ n := by
    rw [push_capacity]; simp [capacity]
  have hit := covers _ n _ cap _ ((restart_eq s g).1.ge h) no
  have bad := (push_prior _ _ _ hit.1 hit.2).1
  simp [marked_clear] at bad

theorem insertion_edges {s : Vertex n} {e : Edges n} {v : Marks n} {a : Edit n}
    {g : Rows n} (hg : edges g = revise e a)
    (h : marked v = paths s e) (add : a.present = true) :
    (drain g n (seed v a)).work.edges ≤ (restart s g).work.edges := by
  obtain ⟨unique,exactly⟩ := visits_exact hg h add
  have sub : (visits g n (seed v a)).Subperm (visits g n (push ⟨clear n,[]⟩ s)) :=
    unique.subperm fun i hi => visits_restart _ _ _ ((exactly i).mp hi).1
  obtain ⟨l,p,b⟩ := sub
  rw [restart,(visits_cost _ _ _).2,(visits_cost _ _ _).2,← (p.map _).sum_eq]
  obtain ⟨rest,e⟩ := b.exists_perm_append
  rw [(e.map _).sum_eq,List.map_append,List.sum_append]
  exact Nat.le_add_right _ _

/-- Logical stack events, excluding adjacency installation and output. -/
def stackCharge (n clears tests active edges : Nat) :=
  n * clears + tests + 4 * active + 2 * edges

/-- Each previously reachable vertex saves an expansion. In addition we
avoid clearing the vector, at the cost of at most one extra seed test. -/
theorem insertion_saves {s : Vertex n} {e : Edges n} {v : Marks n} {a : Edit n}
    {g : Rows n} (hg : edges g = revise e a)
    (h : marked v = paths s e) (add : a.present = true) :
    let kept := (drain g n (seed v a)).work
    let fresh := (restart s g).work
    stackCharge n 0 (1 + (lookup v a.src).toNat) kept.active kept.edges +
      n + 4 * (marked v).ncard ≤ stackCharge n 1 1 fresh.active fresh.edges + 1 := by
  have edge := insertion_edges hg h add
  have count := (drain_seed hg h add).2
  have fresh := (restart_eq s g).2
  simp only [stackCharge]
  cases lookup v a.src <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

end Incremental.Reach
