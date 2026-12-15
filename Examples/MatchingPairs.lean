import Applications.Incremental.Matching.History

/-! Compare the calculated stages with enumeration, including
self-matches and an invalid batch after a duplicate deletion. -/
namespace Examples.MatchingPairs
open Incremental Incremental.Matching Dijkstra.Store
variable {n : Nat} {S : Type}

theorem matching (r : Rule S) (h : Sound cross r) (l u : Bag n) (ps : List (Batch n))
    (p : Batch n) :
    let s := (pipeline n r).replay (start r l u) ps
    let x := ps.foldl submit (bags l u)
    s.1.index.total = (fresh x.val : ℤ) ∧
    s.1.index.total + (attempt r s.1 p).2 = (fresh (submit x p).val : ℤ) ∧
    (pipeline n r).observe s = positive (fresh x.val) := by
  obtain ⟨_,a,c,_,d,_⟩ := history h l u ps p
  simp only [score_cross] at a c d
  exact ⟨a,d,c⟩

theorem self_match (r : Rule S) (h : Sound square r) (l u : Bag n) (ps : List (Batch n)) :
    let s := (pipeline n r).replay (start r l u) ps
    let x := ps.foldl submit (bags l u)
    s.1.index.total = (selfPairs x.val : ℤ) ∧
    (pipeline n r).observe s = positive (selfPairs x.val) := by
  obtain ⟨_,a,c,_⟩ := history h l u ps []
  simp only [score_square] at a c
  exact ⟨a,c⟩

def commands : List (Batch 2) :=
  [[(0,(1,0))], [(0,(0,1))], [(1,(1,1))], [(0,(1,0))], [(0,(-1,0))],
   [(1,(0,-2)),(1,(0,2))], [], [(1,(1,0)),(0,(-1,0)),(0,(-1,0))], [(1,(0,1))]]

abbrev Output := Bool × ℤ × ℤ × Bool

/-- Expose the emitted change on the way to the downstream consumer. -/
def observeStep (r : Rule S) (s : (pipeline n r).State) (p : Batch n) :
    (pipeline n r).State × Output :=
  let (t,d) := attempt r s.1 p
  let (z,y) := testPositive.repair s.2 d
  ((t,z),t.accepted,t.index.total,d,y)

private theorem projection (r : Rule S) (s : (pipeline n r).State) (p : Batch n) :
    let z := observeStep r s p
    (z.1,z.2.2.2.2) = (pipeline n r).repair s p ∧ z.2.2.2.1 = (attempt r s.1 p).2 :=
  ⟨rfl,rfl⟩

def results (r : Rule S) (s : (pipeline n r).State) :
    List (Batch n) → List Output
  | [] => []
  | p::ps =>
    let (t,out) := observeStep r s p
    out::results r t ps

def sample (r : Rule S) := results r (start r [] []) commands

private theorem hand_trace : sample direct =
    [(true,0,0,false),(true,1,1,true),(true,2,1,true),(true,3,1,true),
     (true,2,-1,true),(true,2,0,true),(true,2,0,true),(false,2,0,true),(true,3,1,true)] := by
  decide +kernel

private theorem mixed :
    (0 : ℤ)*1 + 1*0 ≠ (mulMap ℤ).change (0,0) (1,1) := by decide

private theorem current_answer :
    pairs ([] : Bag 1) [] = pairs [0] ([] : Bag 1) ∧
    pairs [] ([0] : Bag 1) ≠ pairs ([0] : Bag 1) [0] := by decide

def symmetric (x : Counts) := (x.1*x.2,x.1+x.2)

private theorem asymmetric :
    symmetric (1,2) = symmetric (2,1) ∧
    symmetric ((1,2)+(1,1)) = symmetric ((2,1)+(1,1)) ∧
    symmetric ((1,2)+(1,0)) ≠ symmetric ((2,1)+(1,0)) := by decide

private theorem swapped :
    let r := cached (lower cross)
    results r (start r [0] [0,0]) ([[(0,(1,-1))],[(0,(1,0))]] : List (Batch 1)) =
    [(true,2,0,true),(true,3,1,true)] := by decide +kernel


private theorem calculated_trace :
    sample (algebra (lower cross)) = sample direct ∧
    sample (cached (lower cross)) = sample direct := by decide +kernel

private theorem self_trace :
    sample (algebra (lower square)) = sample (cached (lower square)) ∧
    (sample (cached (lower square))).map (fun a => a.2.1) = [1,1,2,5,2,2,2,2,2] := by
  decide +kernel

private theorem shared_trace :
    sample (algebra (lower Arithmetic.shared)) = sample (cached (lower Arithmetic.shared)) := by
  decide +kernel

private theorem constant_at_zero :
    let r := algebra (lower (.prim (.literal 1) .unit))
    (start (n := 3) r [] []).1.index.total = 3 := by decide +kernel

private theorem matching_cache (l u : Bag n) (ps : List (Batch n)) :
    ((pipeline n (cached (lower cross))).replay (start (cached (lower cross)) l u) ps).1.index.total
      = (fresh (ps.foldl submit (bags l u)).val : ℤ) :=
  (matching _ (cached_sound cross) l u ps []).1

private theorem self_algebra (l u : Bag n) (ps : List (Batch n)) :
    ((pipeline n (algebra (lower square))).replay (start (algebra (lower square)) l u) ps).1.index.total
      = (selfPairs (ps.foldl submit (bags l u)).val : ℤ) :=
  (self_match _ (algebra_sound square) l u ps).1

private theorem direct_matches (l u : Bag n) :
    (start direct l u).1.index.total = (pairs l u : ℤ) := by
  rw [start_eq]
  exact ((maintain_laws direct_sound).observe (bags l u) _
    ((maintain_laws direct_sound).init _)).trans (count_pairs l u).symm


private theorem paired (x : Counts) (d : ℤ) :
    symmetric (x+(d,d)) =
      ((symmetric x).1 + d*(symmetric x).2 + d*d,(symmetric x).2 + 2*d) := by
  apply Prod.ext <;> simp [symmetric] <;> ring

private theorem separation (x y : World n) (e : fresh x.val = fresh y.val)
    (h : ∀ a, fresh (insertOne x.val a) = fresh (insertOne y.val a)) :
    x = y :=
  Subtype.ext (counts_determined x.property y.property e h)

private theorem unaffected_right (x : Counts) (d : ℤ) :
    let t := save x (.node .times (.arg true) (.arg true))
    t.uses.hit (d,0) = false ∧ refresh (x+(d,0)) (d,0) t = t := by
  simp [save,branch,refresh,Trace.uses,Mask.plus,Mask.hit]

private theorem magnitude :
    let r := cached (lower Arithmetic.magSqr)
    (r.step (1,3) (1,0) (r.start (1,3)).1).2 = 3 := by decide +kernel

end Examples.MatchingPairs
