import Applications.Incremental.Reach.History
import Applications.Incremental.Reach.Visits
import Applications.Incremental.Reach.Distinctions

/-! Cycles, redundant edits and a hidden insertion. -/
namespace Examples.Reachability
open Incremental.Reach Dijkstra.Store Incremental.Growth

def empty (n : Nat) : Rows n := Vector.replicate n []

def cycle : Rows 3 :=
  ([⟨0,1,true⟩,⟨1,2,true⟩,⟨2,1,true⟩] : List (Edit 3)).foldl install (empty 3)

def cutEntry : Edit 3 := ⟨0,1,false⟩
def full : Marks 3 := Vector.replicate 3 true
def rootOnly : Marks 3 := #v[true,false,false]

private theorem fixed_too_large :
    let g := install cycle cutEntry
    (restart 0 cycle).answer = full ∧ (round 0 g full).answer = full ∧
    (solve 0 g full).answer = full ∧ (restart 0 g).answer = rootOnly := by
  decide +kernel

private theorem second_entry :
    let g := install (install cycle ⟨0,2,true⟩) cutEntry
    (restart 0 g).answer = full := by decide +kernel

private theorem absent :
    let g := empty 3
    let a : Edit 3 := ⟨0,1,false⟩
    (restart 0 g).answer = (restart 0 (install g a)).answer ∧
      lookup (restart 0 g).answer a.src = true ∧
      lookup (restart 0 (install g a)).answer a.dst = false := by decide +kernel

private theorem hidden :
    let op := maintain .localStack (0 : Fin 3)
    let z := op.init (empty 3)
    let x := (op.repair z ⟨1,2,true⟩).1
    (show Marks 3 from op.observe z) = op.observe x ∧
    (show Marks 3 from (op.repair z ⟨0,1,true⟩).2) = #v[true,true,false] ∧
    (show Marks 3 from (op.repair x ⟨0,1,true⟩).2) = full := by decide +kernel

private theorem bad_budget :
    let g := install (install (empty 3) ⟨0,1,true⟩) ⟨1,2,true⟩
    let v := #v[false,false,true]
    (restart 0 g).answer = full ∧
    (iterate (round 0 g) 2 v).answer ≠ full := by decide +kernel

private theorem redundant :
    let op := maintain .localStack (0 : Fin 3)
    let z := op.init cycle
    let e : Edit 3 := ⟨0,1,true⟩
    let ds := [e,e,cutEntry,cutEntry,e]
    (show Marks 3 from op.observe (op.replay z ds)) = full := by decide +kernel

private theorem retained_wrong :
    let g := install cycle cutEntry
    step 0 (edges g) (marked full) = marked full ∧ marked full ≠ paths 0 (edges g) := by
  have h := fixed_too_large
  constructor
  · exact (round_eq _ _ _).symm.trans (congrArg marked h.2.1)
  · intro eq
    have e := marked_injective (eq.trans (restart_eq _ _).1.symm)
    have bad : full = rootOnly := e.trans h.2.2.2
    exact (by decide +kernel : full ≠ rootOnly) bad

private theorem deletion_witness :
    let g := install cycle ⟨0,2,true⟩
    paths 0 (revise (edges g) cutEntry) = paths 0 (edges g) := by
  apply (unchanged_delete 0 _ (a := cutEntry) rfl).mpr
  apply Or.inr
  apply Or.inl
  rw [← edges_install,← (restart_eq _ _).1,show (restart 0
      (install (install cycle ⟨0,2,true⟩) cutEntry)).answer = full from second_entry]
  exact show lookup full 1 = true from by decide +kernel

private theorem rows_after_bridge {n : Nat} (s : Vertex n) (g : Rows n) (u v : Vertex n) :
    let a : Edit n := ⟨u,v,true⟩
    let z := (Strategy.localStack.start s g).answer
    let t := visits (install g a) n (seed z a)
    t.Nodup ∧ (∀ i, i ∈ t ↔ i ∈ paths s (edges (install g a)) \ marked z) ∧
    (drain (install g a) n (seed z a)).work.edges =
      (t.map fun i => (lookup (install g a) i).length).sum := by
  have r := visits_exact (edges_install g ⟨u,v,true⟩) (Strategy.start_eq .localStack s g) rfl
  exact ⟨r.1,r.2,(visits_cost _ _ _).2⟩

private theorem live_edge {n : Nat} (s : Vertex n) (e f : Edges n) (u v : Vertex n)
    (hu : u ≠ v) (hv : v ≠ s) (a : e u v) (b : ¬ f u v) :
    Incremental.Future.answers revise (paths s) e ≠
      Incremental.Future.answers revise (paths s) f := by
  intro h
  have eq := (answers_eq_iff s e f).mp h
  exact b (show relevant s f u v from eq ▸ (show relevant s e u v from ⟨hv,hu,a⟩)).2.2

private theorem first_round_cost {n : Nat} (s : Vertex n) (g : Rows n) :
    (round s g (clear n)).work.active = 0 ∧ (round s g (clear n)).work.edges = 0 := by
  have h : (List.finRange n).filter (lookup (clear n)) = [] := by
    simp [List.filter_eq_nil_iff,clear,lookup]
  simpa [h] using round_cost s g (clear n)

private theorem next_frontier {n : Nat} (s u v : Vertex n) (e : Edges n) :
    v ∈ step s (revise e ⟨u,v,true⟩) (paths s e) \ paths s e ↔
    u ∈ paths s e ∧ v ∉ paths s e := by
  simpa using frontier s e (a := ⟨u,v,true⟩) rfl v

private theorem cheaper_insert {n : Nat} (s : Vertex n) (g : Rows n) (u v : Vertex n) :
    let a : Edit n := ⟨u,v,true⟩
    let z := (restart s g).answer
    let kept := (drain (install g a) n (seed z a)).work
    let fresh := (restart s (install g a)).work
    stackCharge n 0 (1 + (lookup z u).toNat) kept.active kept.edges <
      stackCharge n 1 1 fresh.active fresh.edges := by
  have h := (restart_eq s g).1
  have pos : 0 < (marked (restart s g).answer).ncard := by
    rw [h]
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨s,.refl⟩
  have bound := insertion_saves (edges_install g ⟨u,v,true⟩) h rfl
  dsimp only at bound ⊢
  omega

private theorem insert_history {n : Nat} (s u v : Vertex n) (g : Rows n) :
    let op := maintain .localStack s
    let ds : List (Edit n) := [⟨u,v,true⟩,⟨s,u,true⟩]
    v ∈ marked (op.observe (op.replay (op.init g) ds)) := by
  apply (history .localStack s g [⟨u,v,true⟩,⟨s,u,true⟩]).ge
  apply Relation.ReflTransGen.tail (b := u)
  · exact Relation.ReflTransGen.tail .refl (by simp [revise])
  · simp [revise]

end Examples.Reachability
