import Applications.Incremental.Ordered.Tables
import Applications.Incremental.Ordered.Suffix
import Applications.Incremental.Matching.History

/-! Two machines and a change of observation domain. -/
namespace Examples.OrderedRecognition
open LanguageDerivatives Incremental.Ordered Sequences.OrderedSummary

inductive Letter where
  | keep | reset | advance
  deriving DecidableEq, Repr

open Letter

def toggle : Machine Letter (Fin 2) where
  nullable b := b == 1
  next b a := match a with
    | keep => b
    | reset => 0
    | advance => if b = 0 then 1 else 0

def counter (q : Nat) : Machine Letter (Fin (q+1)) where
  nullable b := b == 0
  next b a := match a with
    | keep => b
    | reset => 0
    | advance => b + 1

private theorem initial_insufficient :
    (transition toggle [keep]).get 0 = (transition toggle [reset]).get 0 ∧
    toggle.run 0 [advance,keep] ≠ toggle.run 0 [advance,reset] := by decide +kernel

private theorem order_matters :
    toggle.run 0 [advance,reset] ≠ toggle.run 0 [reset,advance] ∧
    ¬ Function.Injective (fun s => toggle.next s reset) :=
  ⟨by decide,fun h => absurd (h (a₁ := 0) (a₂ := 1) rfl) (by decide)⟩

private theorem old_table_insufficient :
    transition toggle [reset,keep] = transition toggle [reset,reset] ∧
    toggle.run 0 [advance,keep] ≠ toggle.run 0 [advance,reset] := by decide +kernel

def edits : List (Nat × Letter) := [(1,reset),(0,advance)]

private theorem later_edit :
    let op := observe (letter toggle) (accept toggle 0)
    let x := op.init [reset,keep]
    (show Bool from op.observe x) = false ∧
    (show Bool from op.observe (op.replay x [(1,reset)])) = false ∧
    (show Bool from op.observe (op.replay x edits)) = false ∧
    (show Bool from op.observe (op.replay x [(0,advance)])) = true := by decide +kernel

private theorem counting (q : Nat) (w : List Letter) (ps : List (Nat × Letter)) :
    let m := counter q
    let op := observe (letter m) (accept m 0)
    op.observe (op.replay (op.init w) ps) =
      m.run 0 (ps.foldl (substitutions Letter).update w) :=
  recognition _ _ _ _

private theorem wraps :
    let m := counter 2
    let op := observe (letter m) (accept m 0)
    (show Bool from op.observe (op.replay (op.init [advance,keep,advance]) [(1,advance)])) = true := by
  decide +kernel

private theorem convergence :
    let w := #v[keep,reset,advance]
    let z := Suffix.replay toggle w (Suffix.init toggle 0 w) 0 advance
    z.stop = 2 ∧ z.converged = true := by decide +kernel

open Incremental.Matching

def contribution (c : Counts) : Multiplicative ℤ := Multiplicative.ofAdd (c.1*c.2)

theorem sum_products (xs : List Counts) :
    (summary contribution xs).toAdd = (xs.map fun c => c.1*c.2).sum := by
  induction xs with
  | nil => simp
  | cons c xs ih =>
    rw [show c::xs = [c] ++ xs from rfl,summary_append,summary_singleton]
    change c.1*c.2 + (summary contribution xs).toAdd = _
    rw [ih]; rfl

theorem as_pairs {n : Nat} (x : World n) :
    (summary contribution (List.ofFn x.val)).toAdd = (fresh x.val : ℤ) := by
  rw [sum_products,List.map_ofFn,List.sum_ofFn,fresh_eq x.property]
  rfl

theorem set_profile {n : Nat} (x : Input n) (i : Fin n) (d : Counts) :
    (List.ofFn x).set i.val (x i + d) = List.ofFn (increment x (i,d)) := by
  apply List.ext_getElem
  · simp
  · intro j h k
    by_cases e : i.val = j
    · subst j; simp [increment]
    · simp [increment,Fin.ext_iff,e,Ne.symm e]

theorem update_pairs {n : Nat} (x : World n) (i : Fin n) (d : Counts)
    (ok : Legal (increment x.val (i,d))) :
    let op := observe contribution Multiplicative.toAdd
    (op.repair (op.init (List.ofFn x.val)) (i.val,x.val i+d)).2 =
      (fresh (increment x.val (i,d)) : ℤ) := by
  have h := history contribution Multiplicative.toAdd (List.ofFn x.val) [(i.val,x.val i+d)]
  change _ = (summary contribution ((List.ofFn x.val).set i.val (x.val i+d))).toAdd at h
  rw [set_profile] at h
  exact h.trans (as_pairs ⟨_,ok⟩)

private theorem second_pair :
    let op := observe contribution Multiplicative.toAdd
    (op.repair (op.init (List.ofFn (profile ([0] : Bag 2) [0]))) (1,(1,1))).2 = (2 : ℤ) := by
  exact update_pairs (bags ([0] : Bag 2) [0]) 1 (1,1) (by unfold Legal; decide +kernel)

private theorem enters_right (s : Fin 2) (w : List Letter) :
    (transition toggle ([advance] ++ w)).get s =
      (transition toggle w).get (toggle.next s advance) := by
  rw [segment]
  simp [transition,letter]

private theorem suffix_matches {n : Nat} (w : Vector Letter n) (i : Fin n) (a : Letter) :
    let z := Suffix.replay toggle w (Suffix.init toggle 0 w) i a
    toggle.run 0 (w.set i.val a).toList = toggle.nullable z.states[n] :=
  Suffix.run_eq toggle
    (Suffix.replay_valid toggle (Suffix.init_valid toggle 0 w) i a).1

private theorem count_joins (q : Nat) (w : List Letter) (ps : List (Nat × Letter))
    (i : Nat) (a : Letter) :
    let m := counter q
    let op := observe (letter m) (accept m 0)
    let t := op.replay (op.init w) ps
    (Segment.replace (letter m) a t i).joins ≤ 3 * Nat.clog 2 w.length :=
  joins_le _ _ _ _ _ _

private theorem bound_attained :
    let t := Segment.prepare (letter toggle) [keep,keep,keep]
    (Segment.replace (letter toggle) advance t 2).joins + 1 = t.height ∧
    (Segment.replace (letter toggle) advance t 0).joins + 1 < t.height := by
  decide +kernel

private theorem empty_word :
    accept toggle 0 (Segment.prepare (letter toggle) []).effect = false := by decide +kernel

end Examples.OrderedRecognition
