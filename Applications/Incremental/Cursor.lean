import Applications.Sequences.OrderedSummary

/-! Search by position in a concatenation tree. Events occur at the
start of an item. Equal positions retain item and local event order. -/
namespace Incremental.Cursor

variable {A D : Type}

structure Layout (A D : Type) where
  width : A → Nat
  events : A → List D

variable (m : Layout A D)

def extent : List A → Nat
  | [] => 0
  | x :: xs => m.width x + extent xs

def flat (base : Nat) : List A → List (Nat × D)
  | [] => []
  | x :: xs => (m.events x).map (base, ·) ++ flat (base + m.width x) xs

def first (k : Nat) (xs : List (Nat × D)) := xs.find? fun p => k ≤ p.1

theorem flat_append (xs ys : List A) (n : Nat) :
    flat m n (xs ++ ys) = flat m n xs ++ flat m (n + extent m xs) ys := by
  induction xs generalizing n with
  | nil => simp [flat, extent]
  | cons x xs ih => simp [flat, extent, ih, Nat.add_assoc]

theorem extent_append (xs ys : List A) :
    extent m (xs ++ ys) = extent m xs + extent m ys := by
  induction xs with
  | nil => simp [extent]
  | cons _ _ ih => simp [extent, ih, Nat.add_assoc]

structure Summary where
  count : Nat
  width : Nat
  /-- Zero for no events, otherwise one past the last relative position. -/
  reach : Nat
  deriving Repr, DecidableEq

def Summary.join (a b : Summary) : Summary :=
  ⟨a.count + b.count, a.width + b.width,
    max a.reach (if b.reach = 0 then 0 else a.width + b.reach)⟩

def Summary.hits (s : Summary) (n k : Nat) : Bool :=
  s.reach != 0 && k < n + s.reach

theorem Summary.hits_join (a b : Summary) (n k : Nat) :
    (a.join b).hits n k = (a.hits n k || b.hits (n + a.width) k) := by
  apply Bool.eq_iff_iff.mpr
  simp only [join, hits, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq]
  simp only [max_def]
  split_ifs <;> simp only [decide_eq_true_eq] <;> omega

theorem Summary.ext_hits {a b : Summary} (hc : a.count = b.count) (hw : a.width = b.width)
    (hh : ∀ n k, a.hits n k = b.hits n k) : a = b := by
  have r : a.reach = b.reach := by
    have ha := Bool.eq_iff_iff.mp (hh 0 a.reach)
    have hb := Bool.eq_iff_iff.mp (hh 0 b.reach)
    simp only [hits, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at ha hb
    omega
  cases a
  cases b
  congr

instance : Monoid Summary where
  one := ⟨0, 0, 0⟩
  mul := Summary.join
  one_mul a := by
    change Summary.join ⟨0, 0, 0⟩ a = a
    refine Summary.ext_hits (Nat.zero_add _) (Nat.zero_add _) ?_
    intro n k
    rw [Summary.hits_join]
    simp [Summary.hits]
  mul_one a := by
    change a.join ⟨0, 0, 0⟩ = a
    refine Summary.ext_hits rfl rfl ?_
    intro n k
    rw [Summary.hits_join]
    simp [Summary.hits]
  mul_assoc a b c := by
    change (a.join b).join c = a.join (b.join c)
    refine Summary.ext_hits (Nat.add_assoc ..) (Nat.add_assoc ..) ?_
    intro n k
    simp only [Summary.hits_join, Bool.or_assoc]
    simp [Summary.join, Nat.add_assoc]

inductive Tree (A D : Type) where
  | empty
  | leaf (item : A) (width : Nat) (event : Option D)
  | node (info : Summary) (left right : Tree A D)
  deriving Repr

namespace Tree
def info : Tree A D → Summary
  | .empty => ⟨0, 0, 0⟩
  | .leaf _ w e => ⟨1, w, if e.isSome then 1 else 0⟩
  | .node s _ _ => s

def items : Tree A D → List A
  | .empty => []
  | .leaf a _ _ => [a]
  | .node _ l r => l.items ++ r.items

def single (a : A) : Tree A D := .leaf a (m.width a) (m.events a).head?

def cat (l r : Tree A D) := node (l.info.join r.info) l r

@[simp] theorem info_cat (l r : Tree A D) : (cat l r).info = l.info.join r.info := rfl
@[simp] theorem items_cat (l r : Tree A D) : (cat l r).items = l.items ++ r.items := rfl

inductive Valid : Tree A D → Prop where
  | empty : Valid .empty
  | single (a : A) : Valid (single m a)
  | cat {l r} : Valid l → Valid r → Valid (cat l r)

structure Correct (t : Tree A D) : Prop where
  count : t.info.count = t.items.length
  width : t.info.width = extent m t.items
  hits : ∀ n k, t.info.hits n k = (first k (flat m n t.items)).isSome

variable {m}
theorem Valid.correct {t : Tree A D} (h : Valid m t) : Correct m t := by
  induction h with
  | empty => exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | single a =>
    refine ⟨rfl, by simp [Tree.single, items, info, extent], fun n k => ?_⟩
    cases e : m.events a with
    | nil => simp [Tree.single, info, Summary.hits, items, flat, first, e]
    | cons d ds =>
      by_cases hk : k ≤ n <;>
        simp [Tree.single, info, Summary.hits, items, flat, first, e, hk, Nat.lt_succ_iff]
  | cat hl hr il ir =>
    refine ⟨?_, ?_, fun n k => ?_⟩
    · simp [items_cat, info_cat, Summary.join, il.count, ir.count]
    · simp only [items_cat, info_cat, Summary.join, il.width, ir.width]
      rw [extent_append]
    · simp only [items_cat, info_cat, Summary.hits_join, il.hits, ir.hits, il.width, flat_append,
        first, List.find?_append, Option.isSome_or]

/-- The cached measure agrees with the existing ordered summary interface
regardless of tree shape. This alone does not recover the winning item. -/
theorem Valid.ordered {t : Tree A D} (h : Valid m t) :
    Sequences.OrderedSummary.Valid (Valid m) items (fun a => (Tree.single m a).info)
      (t, t.info) := by
  induction h with
  | empty => exact Sequences.OrderedSummary.empty_valid _ _ _ _ .empty rfl
  | single a =>
    refine ⟨.single _, ?_⟩
    exact (Sequences.OrderedSummary.summary_singleton (fun x => (Tree.single m x).info) a).symm
  | cat _ _ hl hr =>
    exact Sequences.OrderedSummary.append_valid _ _ _ Tree.cat
      (fun _ _ => Valid.cat) (fun _ _ _ _ => rfl) hl hr

structure Search (D : Type) where
  answer : Option (Nat × D)
  visits : Nat
  deriving Repr, DecidableEq

def Search.up (s : Search D) := { s with visits := s.visits + 1 }

/-- Count one visited root per recursive call. Each branch reads the
left summary even when it descends right. -/
def seek (t : Tree A D) (n k : Nat) : Search D :=
  match t with
  | .empty => ⟨none, 1⟩
  | .leaf _ _ e => ⟨if k ≤ n then e.map (n, ·) else none, 1⟩
  | .node _ l r =>
    if l.info.hits n k then (l.seek n k).up
    else (r.seek (n + l.info.width) k).up

def height : Tree A D → Nat
  | .empty | .leaf .. => 1
  | .node _ l r => max l.height r.height + 1

theorem visits_le (t : Tree A D) (n k : Nat) : (t.seek n k).visits ≤ t.height := by
  induction t generalizing n with
  | empty | leaf => exact Nat.le_refl 1
  | node _ l r il ir =>
    simp only [seek, height]
    split
    · exact Nat.succ_le_succ ((il n).trans (le_max_left _ _))
    · exact Nat.succ_le_succ ((ir _).trans (le_max_right _ _))

theorem Valid.seek_eq {t : Tree A D} (h : Valid m t) (n k : Nat) :
    (t.seek n k).answer = first k (flat m n t.items) := by
  induction h generalizing n with
  | empty => rfl
  | single a =>
    cases e : m.events a <;> by_cases hk : k ≤ n <;>
      simp [Tree.single, items, seek, flat, e, first, hk, Function.comp_def]
    rw [List.find?_eq_none.mpr (by simp)]
    rfl
  | @cat l r hl hr il ir =>
    rw [items_cat, flat_append]
    change (seek (.node _ l r) n k).answer = _
    rw [seek, hl.correct.hits, hl.correct.width]
    unfold first
    rw [List.find?_append]
    cases he : (flat m n l.items).find? (fun p => decide (k ≤ p.1)) with
    | some p => simpa [first, he, Search.up] using il n
    | none => simpa [first, he, Search.up] using ir (n + extent m l.items)

end Tree

/-- A second use: ordered labels at the starts of timed intervals. -/
def timed : Layout (Nat × List Char) Char := ⟨Prod.fst, Prod.snd⟩

open Tree in
example :
    let t := cat (single timed (3, ['A','B'])) (cat (single timed (2, [])) (single timed (1, ['C'])))
    (t.seek 0 0).answer = some (0,'A') ∧ (t.seek 0 1).answer = some (5,'C') ∧
      (t.seek 0 6).answer = none := by
  intro t
  have v : Valid timed t := .cat (.single _) (.cat (.single _) (.single _))
  rw [v.seek_eq, v.seek_eq, v.seek_eq]
  decide

end Incremental.Cursor
