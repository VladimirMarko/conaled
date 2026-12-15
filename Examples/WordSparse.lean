import Applications.Parallel.PrefixSchedule
import Examples.WordRefresh

/-! Retain a sparse store and a policy private to one compiled plan.
An explicit replace edit starts fresh. WordRewire adds checked plan changes. -/
namespace Applications.Parallel.PrefixDAG.Sparse

variable {A M : Type} [Monoid M] (xs : Nat → List A) (seed : Nat → Measure M)

def descendAt (read : Nat → Option Gate) (t : Store M) :
    Nat → {k : Nat} → Port k → Nat → Option A × Nat
  | _, _, .input j, i => ((xs j)[i]?,0)
  | _, _, .one, _ => (none,0)
  | 0, _, .gate _, _ => (none,0)
  | fuel+1, _, .gate j, i =>
    match read j.val with
    | none => (none,0)
    | some c =>
      let width := (value seed t c.left).width
      let u := if i < width then descendAt read t fuel c.left i
               else descendAt read t fuel c.right (i-width)
      (u.1,u.2+1)

abbrev descend (g : Graph) := @descendAt A M _ xs seed (fun j => g[j]?)

variable {seed} {t : Store M} {w : Network n}

theorem Agrees.descend_eq (ok : Agrees seed t w) (fuel : Nat) (p : Port k) (i : Nat) :
    descend xs seed (graph w) t fuel p i =
    seek xs seed (index seed w) fuel p i := by
  unfold descend
  induction fuel generalizing k i with
  | zero => cases p <;> rfl
  | succ j ih =>
    cases p with
    | one | input => rfl
    | gate u =>
      simp only [descendAt,seek,ok u.val]
      cases hit : (graph w)[u.val]? with
      | none => rfl
      | some c =>
        have le : c.rank ≤ n := by
          have lt := (Array.getElem?_eq_some_iff.mp hit).choose
          rw [size_graph] at lt
          rw [ranked w hit]
          exact lt.le
        simp only [Option.map_some,Gate.fill,ok.read c.left le,ih]

end Applications.Parallel.PrefixDAG.Sparse

namespace StackMachine.Wiring.Incremental
open Applications.Parallel.PrefixDAG Sparse Slots

variable {A M : Type} [Monoid M]

structure Session (A M : Type) where
  net : Graph
  root : Ref
  policy : Policy
  table : Store M
  left : Measure M
  right : Measure M
  x : List A
  y : List A

def Session.info (s : Session A M) :=
  Sparse.value (seeds s.left s.right) s.table (pin s.net.size s.root)

def Session.get (s : Session A M) (i : Nat) :=
  if i < s.info.width then
    descend (seeds s.x s.y) (seeds s.left s.right) s.net s.table s.net.size (pin s.net.size s.root) i
  else (none,0)

variable (μ : A → M)

def start (precompute : Bool) (b : Binding A) : Session A M :=
  let g := graph b.plan.graph
  let a := measureOf μ b.left
  let z := measureOf μ b.right
  let p := if precompute then schedules g else .dynamic (directory g)
  ⟨g,b.root,p,load (seeds a z) b.plan.graph,a,z,b.left,b.right⟩

structure Matches (s : Session A M) (b : Binding A) : Prop where
  net : s.net = graph b.plan.graph
  root : s.root = b.root
  valid : Valid s.net s.policy
  fixed : Fixed (seeds s.left s.right) s.table s.net
  l : s.left = measureOf μ b.left
  r : s.right = measureOf μ b.right
  x : s.x = b.left
  y : s.y = b.right

theorem initial (precompute : Bool) (b : Binding A) : Matches μ (start μ precompute b) b := by
  refine ⟨rfl,rfl,?_,fixed_load _ _,rfl,rfl,rfl,rfl⟩
  cases precompute
  · exact Ranked.dynamic (ranked b.plan.graph)
  · exact .inr rfl

variable {μ} {s : Session A M} {b : Binding A}

theorem Matches.agrees (h : Matches μ s b) :
    Agrees (seeds (measureOf μ b.left) (measureOf μ b.right)) s.table b.plan.graph := by
  have ok := h.fixed
  rw [h.l,h.r,h.net] at ok
  exact (fixed_iff _).mp ok

theorem Matches.info_eq (h : Matches μ s b) : s.info = (b.fresh μ).info := by
  unfold Session.info
  rw [h.net,h.l,h.r,h.root,size_graph]
  exact (h.agrees.read _ le_rfl).symm

theorem Matches.get_eq (h : Matches μ s b) (i : Nat) : s.get i = (b.fresh μ).get i := by
  rw [Session.get,h.info_eq,h.x,h.y,h.l,h.r,h.root,h.net,size_graph,View.get]
  split
  · exact h.agrees.descend_eq _ _ _ _
  · rfl

variable [DecidableEq M] (μ : A → M)

def change (s : Session A M) (x y : List A) :=
  let l := measureOf μ x
  let r := measureOf μ y
  let u := repair s.net s.policy s.left s.right l r s.table
  ({s with table := u.1.1,left := l,right := r,x,y},u.1.2,u.2)

def advance (precompute : Bool) (s : Session A M) : Edit A → Session A M
  | .change x y => (change μ s x y).1
  | .replace v => start μ precompute v

variable {μ}

theorem Matches.change (h : Matches μ s b) (x y : List A) :
    Matches μ (Incremental.change μ s x y).1 (b.next (.change x y)) ∧
    (Incremental.change μ s x y).2.1.length ≤ s.net.size := by
  have hg : Ranked s.net := h.net.symm ▸ ranked b.plan.graph
  have ok := h.fixed.repair (measureOf μ x) (measureOf μ y) hg h.valid
  exact ⟨⟨h.net,h.root,h.valid,ok.1,rfl,rfl,rfl,rfl⟩,ok.2⟩

theorem Matches.history (h : Matches μ s b) (precompute : Bool) (es : List (Edit A)) :
    Matches μ (es.foldl (advance μ precompute) s) (es.foldl Binding.next b) := by
  induction es generalizing s b with
  | nil => exact h
  | cons e es ih =>
    rw [List.foldl_cons,List.foldl_cons]
    apply ih
    cases e with
    | replace v => exact initial μ precompute v
    | change x y => exact (h.change x y).1

end StackMachine.Wiring.Incremental
