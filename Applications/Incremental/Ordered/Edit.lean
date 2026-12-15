import Applications.Incremental.Ordered.Fold
import Applications.Incremental.Pass

/-! Rank substitution changes a single leaf and reconstructs its ancestor
summaries. Out-of-range positions have the semantics of List.set. -/
namespace Incremental.Ordered
open Sequences.OrderedSummary Stateful
variable {A M B : Type} [Monoid M] (measure : A → M)

namespace Segment

structure Repair (A M : Type) where
  tree : Segment A M
  joins : Nat

def replace (a : A) : Segment A M → Nat → Repair A M
  | .empty,_ => ⟨.empty,0⟩
  | .leaf x m,i => ⟨if i = 0 then .leaf a (measure a) else .leaf x m,0⟩
  | .node _ _ l r,i =>
    if i < l.size then
      let z := replace a l i
      ⟨z.tree.join r,z.joins + 1⟩
    else
      let z := replace a r (i-l.size)
      ⟨l.join z.tree,z.joins + 1⟩

variable {measure} {xs : List A} {t : Segment A M}

theorem Represents.replace (h : Represents measure t xs) (a : A) (i : Nat) :
    let z := Segment.replace measure a t i
    Represents measure z.tree (xs.set i a) ∧ z.tree.height = t.height ∧
      z.joins + 1 ≤ t.height := by
  induction h generalizing i with
  | empty => exact ⟨.empty,rfl,le_rfl⟩
  | leaf x =>
    cases i with
    | zero => exact ⟨.leaf a,rfl,le_rfl⟩
    | succ i => exact ⟨.leaf x,rfl,le_rfl⟩
  | @join l r xs ys hl hr il ir =>
    simp only [Segment.join,Segment.replace,hl.size_eq]
    split
    · rename_i lt
      obtain ⟨v,e,c⟩ := il i
      rw [List.set_append_left i a lt]
      exact ⟨.join v hr,congrArg (fun k => max k r.height + 1) e,
        Nat.succ_le_succ (c.trans (le_max_left _ _))⟩
    · rename_i ge
      obtain ⟨v,e,c⟩ := ir (i-xs.length)
      rw [List.set_append_right i a (Nat.le_of_not_lt ge)]
      refine ⟨?_,congrArg (fun k => max l.height k + 1) e,
        Nat.succ_le_succ (c.trans (le_max_right _ _))⟩
      simpa only [Segment.join,hl.size_eq] using Represents.join hl v

end Segment

abbrev substitutions (A : Type) : ChangeObj :=
  ⟨List A,Nat × A,fun xs p => xs.set p.1 p.2⟩

def Valid (xs : List A) (t : Segment A M) :=
  t.Represents measure xs ∧ t.height ≤ 3 * Nat.clog 2 xs.length + 1

abbrev observe (f : M → B) : Ops (substitutions A) (replacement B) where
  State := Segment A M
  init := Segment.prepare measure
  repair t p :=
    let z := Segment.replace measure p.2 t p.1
    (z.tree,f z.tree.effect)
  observe t := f t.effect

theorem observe_laws (f : M → B) :
    Laws (f ∘ summary measure) (observe measure f) (Valid measure) where
  init := Segment.prepare_spec measure
  repair xs t p h := by
    obtain ⟨v,e,_⟩ := h.1.replace p.2 p.1
    refine ⟨v,?_⟩
    change (Segment.replace measure p.2 t p.1).tree.height ≤
      3 * Nat.clog 2 (xs.set p.1 p.2).length + 1
    rw [e,List.length_set]
    exact h.2
  observe _ _ h := congrArg f h.1.effect_eq
  boundary _ _ _ _ := rfl

theorem history (f : M → B) (xs : List A) (ps : List (Nat × A)) :
    let op := observe measure f
    op.observe (op.replay (op.init xs) ps) =
      f (summary measure (ps.foldl (substitutions A).update xs)) :=
  (observe_laws measure f).replay xs _ ((observe_laws measure f).init xs) ps


/-- The next edit still visits at most one root-to-leaf path,
regardless of the prefix. -/
theorem joins_le (f : M → B) (xs : List A) (ps : List (Nat × A)) (i : Nat) (a : A) :
    let op := observe measure f
    let t := op.replay (op.init xs) ps
    (Segment.replace measure a t i).joins ≤ 3 * Nat.clog 2 xs.length := by
  have bound (ys : List A) (t : Segment A M) (v : Valid measure ys t)
      (us : List (Nat × A)) :
      (Segment.replace measure a ((observe measure f).replay t us) i).joins ≤
        3 * Nat.clog 2 ys.length := by
    induction us generalizing ys t with
    | nil => exact Nat.le_of_succ_le_succ ((v.1.replace a i).2.2.trans v.2)
    | cons p us ih =>
      have h := ih _ _ ((observe_laws measure f).repair ys t p v)
      simp only [substitutions,List.length_set] at h
      exact h
  exact bound xs _ (Segment.prepare_spec measure xs) ps

end Incremental.Ordered
