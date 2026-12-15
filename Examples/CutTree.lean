import Applications.Incremental.Reach.Guide
import Examples.Reachability

/-! A detached cycle and two distinct possibilities for restoring a branch. -/
namespace Examples.CutTree
open Incremental.Reach Dijkstra.Store Examples.Reachability

def side : List (Edit 5) := [⟨0,1,true⟩,⟨0,4,true⟩,⟨1,2,true⟩,⟨2,3,true⟩,⟨4,2,true⟩]
def loopBack : Edit 5 := ⟨3,1,true⟩
def cycleEdges : List (Edit 5) := [⟨0,1,true⟩,⟨1,2,true⟩,⟨2,1,true⟩]
def cut : Edit 5 := ⟨0,1,false⟩

def startTree (ds : List (Edit 5)) : Guide 5 :=
  let g := ds.foldl install (empty 5)
  ⟨discover 0 g,g,incomingRows g⟩

private theorem tree_shape :
    let z := startTree side
    let u := startTree (side++[loopBack])
    z.links = u.links ∧ z.links = [(2,3),(1,2),(0,1),(0,4)] ∧
    (prune 0 cut z.links).seen = #v[true,false,false,false,true] := by decide +kernel

-- A sentinel with empty links makes an accidental restart visible even
-- when another path would restore every mark.
private theorem restart_trigger :
    let z := startTree (side++[loopBack])
    let probe := fun a => (repairTree (fun _ => singleton 0) (empty 5) z.toForest a).links
    probe ⟨4,2,false⟩ = z.links ∧ probe ⟨4,3,false⟩ = z.links ∧
    probe cut = [] ∧ z.links ≠ [] := by decide +kernel

private theorem detach :
    (Guide.next 0 (startTree cycleEdges) cut).seen = #v[true,false,false,false,false] ∧
    (Guide.next 0 (startTree side) cut).seen = #v[true,false,true,true,true] ∧
    (Guide.next 0 (startTree (side++[loopBack])) cut).seen = #v[true,true,true,true,true] := by
  decide +kernel

private theorem hidden :
    let z := Guide.next 0 (startTree []) ⟨1,2,true⟩
    z.seen = (startTree []).seen ∧
    (Guide.next 0 z ⟨0,1,true⟩).seen = #v[true,true,true,false,false] := by decide +kernel

variable {n : Nat} {s : Vertex n} {g : Rows n} {f : Forest n}

private theorem surviving_paths (h : Certified s (edges g) f) (a : Edit n)
    (del : a.present = false) :
    let b := prune s a f.links
    WellFounded (chosen b.links) ∧ marked b.seen = paths s (revise (chosen f.links) a) :=
  ⟨(h.rooted.prune_spec a).1.wellFounded,h.rooted.prune_eq a del⟩

private theorem cut_route (h : Certified s (edges g) f) (a : Edit n)
    (del : a.present = false) (v : Vertex n)
    (out : v ∉ marked (prune s a f.links).seen) :
    let b := prune s a f.links
    let u := install g a
    let r := incomingRows u
    v ∈ marked (selective s u r f a).seen ↔
      ∃ i ∈ marked b.seen, ∃ j, chosen (incoming r f.seen b.seen) i j ∧
        Relation.ReflTransGen (edges u) j v :=
  crossing_iff (edges_install g a) (incomingRows_spec _) h del v out

private theorem saved_expansions (h : Certified s (edges g) f) (a : Edit n)
    (del : a.present = false) :
    let u := install g a
    let b := prune s a f.links
    let xs := incoming (incomingRows u) f.seen b.seen
    let z := enter b.seen xs ⟨b,[]⟩
    (drain u n z.forget).work.active + (marked b.seen).ncard = (restart s u).work.active :=
  (selective_spec (edges_install g a) (incomingRows_spec _) h del).2.trans
    (restart_eq s _).2.symm

private theorem same_marks (h : Certified s (edges g) f) (a : Edit n) :
    let u := install g a
    (fixTree s u (incomingRows u) f a).seen = (rebuildOnCut s u f a).seen :=
  marked_injective ((fixTree_spec h a (incomingRows_spec _)).exact_set.trans
    (fallback_spec h a).exact_set.symm)

private theorem compare_prefixes (s : Vertex n) (g : Rows n) (xs : List (Edit n)) :
    let op := guided s
    let base := maintain .localStack s
    op.observe (op.replay (op.init g) xs) = base.observe (base.replay (base.init g) xs) :=
  (guided_history s g xs).trans
    ((laws .localStack s).replay g _ ((laws .localStack s).init g) xs).symm

end Examples.CutTree
