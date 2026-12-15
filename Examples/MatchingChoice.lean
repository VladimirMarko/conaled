import Applications.Incremental.Matching.Policy

/-! Stale roots and stale descendant traces have distinct failure cases. -/
namespace Examples.MatchingChoice
open Incremental Matching Dijkstra.Store
variable {n : Nat}

def move : Batch 2 := [(0,(-1,0)),(1,(1,0))]
def later : Batch 2 := [(1,(-1,0))]
def rule := cached (lower cross)

def stale (old new : (pipeline n rule).State) : (pipeline n rule).State :=
  let rows := Vector.ofFn fun i => ((lookup new.1.index.rows i).1,(lookup old.1.index.rows i).2)
  ({new.1 with index := {new.1.index with rows := rows}},new.2)

private theorem transfer :
    let before := start rule ([0] : Bag 2) [0,1]
    let first := respond (rebuild (lower cross)) rule before (fun _ => false,move)
    let next : Command 2 := (fun _ => true,later)
    first.2 = (true,1,0,true) ∧
    (respond (rebuild (lower cross)) rule first.1 next).2 = (true,0,-1,false) ∧
    (respond (rebuild (lower cross)) rule (stale before first.1) next).2 = (true,1,0,true) := by
  decide +kernel

private theorem after_transfer :
    let x : Bag 2 := [0]
    let y : Bag 2 := [0,1]
    let ps : List (Command 2) := [(fun _ => false,move)]
    let next : Command 2 := (fun _ => true,later)
    let v := play (rebuild (lower cross)) rule x y ps
    let z := respond (rebuild (lower cross)) rule v next
    z.2.2.1 = (fresh (submit (submit (bags x y) move) later).val : ℤ) :=
  (respond_spec (rebuild_agrees cross) (cached_sound cross) [0] [0,1]
    [(fun _ => false,move)] (fun _ => true,later)).2.2.1

def grouped : Expr := .node .times (.arg false) (.node .plus (.arg true) (.lit 0))

private theorem stale_inner :
    let x : Counts := (1,2)
    let y : Counts := (2,1)
    let d : Counts := (1,0)
    value x grouped = value y grouped ∧
    (refresh (y+d) d (save x grouped)).result = 6 ∧
    (refresh (y+d) d (save y grouped)).result = 3 := by decide +kernel

private theorem same_selectors (n : Nat) :
    withoutTrace.bounded n = withoutTrace.choose n ∧
    withTrace.bounded n = withTrace.choose n := by
  rw [Rate.bounded_eq _ (by decide +kernel),Rate.bounded_eq _ (by decide +kernel),
    Rate.choose_eq,Rate.choose_eq]
  exact ⟨rfl,rfl⟩

private theorem arbitrary_algebra (l u : Bag n) (ps : List (Command n)) :
    let r := algebra (lower cross)
    play plain r l u ps = (pipeline n r).replay (start r l u) (ps.map Prod.snd) :=
  play_eq plain_agrees (algebra_sound cross) l u ps

private theorem optimal_trace (l u : Bag n) (ps : List (Command n)) :
    let cost := withTrace.cost (n := n)
    let pay := bill (rebuild (lower cross)) rule cost (start rule l u).1
    pay (ps.map fun p => (withTrace.bounded n,p.2)) ≤ pay ps := by
  rw [withTrace.bounded_eq (by decide +kernel)]
  exact cheapest_le (rebuild_agrees cross) (cached_sound cross) _ _
    (history (cached_sound cross) l u [] []).1

private theorem fused_price (l u : Bag n) (p : Batch n) (keep : Bool) :
    let s := (start rule l u).1
    let q := (group s.scratch p).2
    fused (lower cross) s p = attempt rule s p ∧ 10 * q.length ≤ withTrace.cost q keep := by
  have v := (history (cached_sound cross) l u [] p).1
  exact ⟨fused_eq v p,retotal_le v.2 p keep⟩

end Examples.MatchingChoice
