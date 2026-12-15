import Applications.Parallel.PrefixIndex

/-! Refresh a fixed network in order. Compare child measures to stop
propagation even when distinct inputs give the same measurement. -/
namespace Applications.Parallel.PrefixDAG

variable {M : Type}

def Same (a b : Measure M) := a.width = b.width ∧ a.total = b.total

instance [DecidableEq M] (a b : Measure M) : Decidable (Same a b) := by
  unfold Same
  infer_instance

theorem Same.eq {a b : Measure M} (h : Same a b) : a = b := by
  cases a; cases b; simp_all [Same]

def Covers (old part : Table M) := ∀ i < part.size, old[i]? = part[i]?

variable {old part : Table M}

theorem Covers.pop {row : Row M} (h : Covers old (part.push row)) : Covers old part := by
  intro i bound
  rw [h i (by simp; omega),Array.getElem?_push,ite_eq_right (Nat.ne_of_lt bound)]

theorem Covers.last {row : Row M} (h : Covers old (part.push row)) :
    old[part.size]? = some row := by
  rw [h _ (by simp),Array.getElem?_push,ite_eq_left rfl]

variable [Monoid M]

theorem Covers.read_eq (h : Covers old part) (size : part.size = n)
    (seed : Nat → Measure M) (p : Port n) :
    read seed old p = read seed part p := by
  cases p with
  | one | input => rfl
  | gate i => simp only [read,h i.val (size.symm ▸ i.isLt : i.val < part.size)]

variable [DecidableEq M] (before after : Nat → Measure M)

/-- The second result counts recombinations. Even clean rows pay for
a scan, child comparisons and an entry in the new array. -/
def refresh (table : Table M) : Network n → Table M × Nat
  | .empty => (#[],0)
  | .push w l r =>
    let (t,k) := refresh table w
    let a := read after t l
    let b := read after t r
    if Same (read before table l) a ∧ Same (read before table r) b then
      match table[t.size]? with
      | some row => (t.push row,k)
      | none => (t.push ⟨_,l,r,combine a b⟩,k+1)
    else (t.push ⟨_,l,r,combine a b⟩,k+1)

theorem refresh_eq (w : Network n) (h : Covers old (index before w)) :
    (refresh before after old w).1 = index after w ∧
    (refresh before after old w).2 ≤ n := by
  induction w with
  | empty => exact ⟨rfl,Nat.le_refl _⟩
  | @push n w l r ih =>
    rw [index] at h
    obtain ⟨eq,le⟩ := ih h.pop
    have last := h.last
    rw [size_index] at last
    simp only [refresh,eq,index,h.pop.read_eq (size_index before w) before,
      size_index,last]
    split
    · next same =>
      rw [same.1.eq,same.2.eq]
      exact ⟨rfl,Nat.le_succ_of_le le⟩
    · exact ⟨rfl,Nat.succ_le_succ le⟩

end Applications.Parallel.PrefixDAG
