import Applications.Parallel.PrefixDAG
import Applications.Sequences.OrderedSummary

/-! Evaluate a binary network once in gate order. Every row retains
the earlier ports, expanded width and a monoid summary. -/
namespace Applications.Parallel.PrefixDAG
open Sequences.OrderedSummary

variable {A M : Type} [Monoid M]

structure Measure (M : Type) where
  width : Nat
  total : M

structure Row (M : Type) where
  rank : Nat
  left : Port rank
  right : Port rank
  data : Measure M

abbrev Table (M : Type) := Array (Row M)

variable (μ : A → M) (xs : Nat → List A)

def measureOf (w : List A) : Measure M := ⟨w.length,summary μ w⟩

/-- The out-of-range default makes lookup total. For represented
ports, `Represents.correct` shows the corresponding entry is present
by using the evidence in `Represents.fork`. -/
def read (seed : Nat → Measure M) (t : Table M) : Port n → Measure M
  | .one => ⟨0,1⟩
  | .input i => seed i
  | .gate i => (t[i.val]?.map Row.data).getD ⟨0,1⟩

def combine (a b : Measure M) : Measure M :=
  ⟨a.width+b.width,a.total*b.total⟩

def index (seed : Nat → Measure M) : Network n → Table M
  | .empty => #[]
  | .push w l r =>
    let t := index seed w
    t.push ⟨_,l,r,combine (read seed t l) (read seed t r)⟩

theorem size_index (seed : Nat → Measure M) (w : Network n) :
    (index seed w).size = n := by
  induction w with
  | empty => rfl
  | push _ _ _ ih => rw [index,Array.size_push,ih]

inductive Represents (t : Table M) : {n : Nat} → Port n → List A → Prop
  | one : Represents t (Port.one (n := n)) []
  | input (i : Nat) : Represents t (Port.input (n := n) i) (xs i)
  | fork {i : Fin n} {l r : Port i.val} {u v : List A} :
      t[i.val]? = some ⟨i.val,l,r,measureOf μ (u ++ v)⟩ →
      Represents t l u → Represents t r v →
      Represents t (.gate i) (u ++ v)

variable {μ xs} {t : Table M} {p : Port n} {u : List A}

theorem Represents.extend (h : Represents μ xs t p u) (row : Row M) :
    Represents μ xs (t.push row) p u := by
  induction h with
  | one => exact .one
  | input => exact .input _
  | @fork n i l r u v e _ _ ih jh =>
    apply Represents.fork _ ih jh
    have lt : i.val < t.size := by
      by_contra bad
      rw [Array.getElem?_eq_none (Nat.le_of_not_gt bad)] at e
      contradiction
    rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt lt), e]

theorem Represents.correct (h : Represents μ xs t p u)
    {seed : Nat → Measure M} (hs : ∀ i, seed i = measureOf μ (xs i)) :
    read seed t p = measureOf μ u := by
  cases h with
  | one => simp [read,measureOf]
  | input => exact hs _
  | fork e _ _ => simp [read,e]

theorem Represents.cast {i : Fin n} (h : Represents μ xs t (.gate i) u) :
    Represents μ xs t (.gate i.castSucc) u := by
  cases h with
  | fork e l r => exact .fork e l r

variable (μ xs) {seed : Nat → Measure M}

theorem indexed (hs : ∀ i, seed i = measureOf μ (xs i)) (w : Network n) (p : Port n) :
    Represents μ xs (index seed w) p (p.run xs [] (w.run xs [] List.append)) := by
  induction w with
  | empty =>
    cases p with
    | one => exact .one
    | input => exact .input _
    | gate i => exact Fin.elim0 i
  | @push n w a b ih =>
    cases p with
    | one => exact .one
    | input => exact .input _
    | gate i =>
      cases i using Fin.lastCases with
      | last =>
        simp only [Port.run,Network.run,Fin.lastCases_last,index]
        refine Represents.fork ?_ ((ih a).extend _) ((ih b).extend _)
        rw [Array.getElem?_push, size_index, ite_eq_left (show (Fin.last n).val = n from rfl), (ih a).correct hs, (ih b).correct hs]
        simp [combine,measureOf,Port.run]
      | cast i =>
        simp only [Port.run,Network.run,Fin.lastCases_castSucc,index]
        exact ((ih (.gate i)).cast).extend _

end Applications.Parallel.PrefixDAG

namespace Applications.Parallel.PrefixDAG
variable {A M : Type} [Monoid M] (xs : Nat → List A) (seed : Nat → Measure M) (t : Table M)

/-- Return the optional element and number of internal gates visited.
The cost excludes scanning inside an input payload. -/
def seek : Nat → {n : Nat} → Port n → Nat → Option A × Nat
  | _, _, .input j, i => ((xs j)[i]?,0)
  | _, _, .one, _ => (none,0)
  | 0, _, .gate _, _ => (none,0)
  | fuel+1, _, .gate j, i =>
    match t[j.val]? with
    | none => (none,0)
    | some row =>
      let width := (read seed t row.left).width
      let result := if i < width then seek fuel row.left i else seek fuel row.right (i-width)
      (result.1,result.2+1)

variable {μ : A → M} {xs seed t} {p : Port n} {u : List A}

theorem Represents.seek_eq (h : Represents μ xs t p u)
    (hs : ∀ j, seed j = measureOf μ (xs j)) (i fuel : Nat) (enough : n ≤ fuel) :
    (seek xs seed t fuel p i).1 = u[i]? ∧ (seek xs seed t fuel p i).2 ≤ fuel := by
  induction h generalizing i fuel with
  | input => simp [seek]
  | one => simp [seek]
  | @fork n j l r u v e hl hr ih jh =>
    cases fuel with
    | zero => exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le j.isLt enough)).elim
    | succ k =>
      have smaller : j.val ≤ k := by omega
      simp only [seek,e,hl.correct hs,measureOf]
      split
      · next lt =>
        rw [List.getElem?_append_left lt]
        exact ⟨(ih i k smaller).1,Nat.succ_le_succ (ih i k smaller).2⟩
      · next ge =>
        rw [List.getElem?_append_right (Nat.le_of_not_gt ge)]
        exact ⟨(jh _ k smaller).1,Nat.succ_le_succ (jh _ k smaller).2⟩

end Applications.Parallel.PrefixDAG
