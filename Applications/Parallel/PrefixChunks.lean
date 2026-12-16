import Applications.Incremental.WeightJoin
import Applications.Parallel.PrefixIndex

/-! Index a shared concatenation by its nonempty slots. Rebalance with
persistent joins, without computing the expanded leaf list used in the
specification. Keep payloads external so equal lengths permit reuse. -/
namespace Applications.Parallel.PrefixDAG.Chunks
open Incremental.Cursor Weight
variable {A : Type}

abbrev Rope := Tree Nat Unit

def layout (width : Nat → Nat) : Layout Nat Unit := ⟨width, fun _ => []⟩

def decode (xs : Nat → List A) (ids : List Nat) := ids.flatMap xs

theorem decode_length (xs : Nat → List A) (ids : List Nat) :
    (decode xs ids).length = extent (layout (fun j => (xs j).length)) ids := by
  induction ids with
  | nil => rfl
  | cons j ids ih => simp [decode,extent,layout] at *;exact ih

def get (xs : Nat → List A) (t : Rope) (i : Nat) : Option A × Nat :=
  if i < t.info.width then
    match t.covering i with
    | none => (none,0)
    | some (j,k,n) => ((xs j)[k]?,n)
  else (none,0)

theorem get_eq {xs : Nat → List A} {t : Rope}
    (h : Balanced (layout (fun j => (xs j).length)) t) (i : Nat) :
    (get xs t i).1 = (decode xs t.items)[i]? ∧ (get xs t i).2 ≤ rank t.info.count + 1 := by
  unfold get
  split
  · next lt =>
    obtain ⟨p,e,r⟩ := h.valid.partition i lt
    rw [Tree.covering_eq,e]
    refine ⟨?_, r.cost.trans h.height_le⟩
    change (xs p.item)[p.offset]? = _
    rw [r.rows, r.position, ← decode_length]
    unfold decode
    rw [List.flatMap_append, List.flatMap_cons,List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_append_left r.inside]
  · next ge =>
    rw [List.getElem?_eq_none (by rw [decode_length, ← h.valid.correct.width];omega)]
    exact ⟨rfl,Nat.zero_le _⟩

end Applications.Parallel.PrefixDAG.Chunks

namespace Applications.Parallel.PrefixDAG.Chunks
open Incremental.Cursor Weight
variable {A : Type}

/-- Append chunks directly to a suffix. The count charges tree visits,
including the empty root. Each emitted cell belongs to one leaf append. -/
def emit (xs : Nat → List A) : Rope → List A → List A × Nat
  | .empty, tail => (tail,1)
  | .leaf i _ _, tail => (xs i ++ tail,1)
  | .node _ l r, tail =>
    let y := emit xs r tail
    let x := emit xs l y.1
    (x.1, x.2+y.2+1)

theorem emit_eq (xs : Nat → List A) (t : Rope) (tail : List A) :
    (emit xs t tail).1 = decode xs t.items ++ tail := by
  induction t generalizing tail with
  | empty => rfl
  | leaf => simp [emit,decode,Tree.items]
  | node _ _ _ hl hr =>
    simp only [emit,hl,hr,Tree.items,decode,List.flatMap_append,List.append_assoc]

theorem visits {t : Rope} {m : Layout Nat Unit} (h : Balanced m t) (xs : Nat → List A)
    (tail : List A) :
    (emit xs t tail).2 = if t.info.count = 0 then 1 else 2*t.info.count-1 := by
  induction h generalizing tail with
  | empty => rfl
  | single => rfl
  | @cat a b _ _ close hl hr =>
    rw [Tree.info_cat]
    simp only [Tree.cat,emit,hl,hr,Summary.join]
    unfold Close at close
    have ha : a.info.count ≠ 0 := by omega
    have hb : b.info.count ≠ 0 := by omega
    have hc : a.info.count + b.info.count ≠ 0 := by omega
    rw [ite_eq_right ha, ite_eq_right hb]
    change 2*a.info.count-1+(2*b.info.count-1)+1 = if a.info.count + b.info.count = 0 then 1 else 2*(a.info.count+b.info.count)-1
    rw [ite_eq_right hc]
    omega

end Applications.Parallel.PrefixDAG.Chunks

namespace Applications.Parallel.PrefixDAG.Chunks
open Incremental.Cursor Weight

abbrev Rows := Array (Result Nat Unit)
variable {M A : Type} (width : Nat → Nat) (t : Table M)

def fetch (rows : Rows) : Port n → Rope
  | .one => .empty
  | .input j => if width j = 0 then .empty else Tree.single (layout width) j
  | .gate j => (rows[j.val]?.map Result.tree).getD .empty

def step (rows : Rows) (i : Nat) : Result Nat Unit :=
  match t[i]? with
  | none => ⟨.empty,0,0⟩
  | some r => Weight.join (fetch width rows r.left) (fetch width rows r.right)

def build : Nat → Rows
  | 0 => #[]
  | k+1 =>
    let prior := build k
    prior.push (step width t prior k)

theorem size_build (k : Nat) : (build width t k).size = k := by
  induction k <;> simp_all [build]

theorem row {i k : Nat} (lt : i < k) :
    (build width t k)[i]? = some (step width t (build width t i) i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [build,Array.getElem?_push,size_build]
    by_cases e : i = k
    · subst i; simp
    · simpa [e] using ih (by omega)

def indexAt (p : Port n) := fetch width (build width t n) p

structure Models (xs : Nat → List A) (r : Rope) (word : List A) : Prop where
  balanced : Balanced (layout (fun j => (xs j).length)) r
  text : decode xs r.items = word
  positive : ∀ j ∈ r.items, 0 < (xs j).length

variable {t} [Monoid M] {xs : Nat → List A} {μ : A → M} {p : Port n} {u : List A}

theorem models (h : Represents μ xs t p u) :
    Models xs (indexAt (fun j => (xs j).length) t p) u := by
  induction h with
  | one => exact ⟨.empty,rfl, by simp [indexAt,fetch,Tree.items]⟩
  | input i =>
    simp only [indexAt,fetch]
    split
    · next e => exact ⟨.empty, (List.eq_nil_of_length_eq_zero e).symm,by simp [Tree.items]⟩
    · next e =>
      refine ⟨.single _, ?_, ?_⟩
      · simp [Tree.single,Tree.items,decode]
      · simpa [Tree.single,Tree.items] using Nat.pos_of_ne_zero e
  | @fork n j l r u v e _ _ ih jh =>
    have h := join_spec ih.balanced jh.balanced
    rw [indexAt,fetch,row _ _ j.isLt]
    simp only [Option.map_some,Option.getD_some,step,e]
    unfold indexAt at h
    refine ⟨h.balanced, ?_, ?_⟩
    · rw [h.rows]
      simpa [decode,indexAt] using congrArg₂ List.append ih.text jh.text
    · rw [h.rows]
      intro i hi
      exact (List.mem_append.mp hi).elim (ih.positive i) (jh.positive i)

end Applications.Parallel.PrefixDAG.Chunks

namespace Applications.Parallel.PrefixDAG.Chunks
open Incremental.Cursor Weight
variable {M : Type} [Monoid M] {s t : Nat → Measure M} (w : Nat → Nat)

omit [Monoid M] in
theorem before_push (a : Table M) (x : Row M) (i : Nat) (hi : i ≤ a.size) :
    build w (a.push x) i = build w a i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [build,ih (by omega)]
    simp only [step,Array.getElem?_push,ite_eq_right (show i ≠ a.size by omega)]

/-- The supplementary directory reads edges and the supplied widths.
It ignores all stored gate totals. -/
theorem independent (net : Network n) :
    build w (index s net) n = build w (index t net) n := by
  induction net with
  | empty => rfl
  | @push n prior l r ih =>
    simp only [build]
    simp only [index,before_push w (index s prior) _ n (size_index _ _).ge,before_push w (index t prior) _ n (size_index _ _).ge,step,
      Array.getElem?_push,size_index,ite_true,ih]

end Applications.Parallel.PrefixDAG.Chunks

namespace Applications.Parallel.PrefixDAG.Chunks
open Incremental.Cursor Weight
variable {A : Type} {xs : Nat → List A} {r : Rope} {u : List A}

theorem Models.count (h : Models xs r u) : r.info.count ≤ u.length := by
  rw [h.balanced.valid.correct.count,← h.text]
  have all := h.positive
  generalize r.items = ids at all ⊢
  induction ids with
  | nil => exact Nat.zero_le _
  | cons j ids ih =>
    have := ih (fun k m => all k (List.mem_cons_of_mem _ m))
    have := all j List.mem_cons_self
    simp only [decode,List.length_cons,List.flatMap_cons,List.length_append] at *
    omega

theorem Models.lookup (h : Models xs r u) (i : Nat) :
    (get xs r i).1 = u[i]? ∧ (get xs r i).2 ≤ 3 * Nat.clog 2 r.info.count + 1 := by
  obtain ⟨e,c⟩ := get_eq h.balanced i
  rw [h.text] at e
  exact ⟨e,c.trans (Nat.add_le_add_right (rank_le _) _)⟩

theorem Models.enumerate (h : Models xs r u) :
    (emit xs r []).1 = u ∧ (emit xs r []).2 ≤ 2*u.length + 1 := by
  rw [emit_eq,h.text,List.append_nil,visits h.balanced]
  have := h.count
  split <;> exact ⟨rfl,by omega⟩

end Applications.Parallel.PrefixDAG.Chunks
