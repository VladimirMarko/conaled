import Applications.Parallel.PrefixSchedule

/-! Compare independently supplied plans at instruction granularity.
Array position and stored rank agree for graphs of typed networks. -/
namespace Applications.Parallel.PrefixDAG.Sparse

deriving instance DecidableEq for Gate

def compareRange (a b : Graph) (lo len : Nat) :=
  (List.range' lo len).all fun j => decide (a[j]? = b[j]?)

def checkPrefix (a b : Graph) (i : Nat) :=
  decide (i ≤ a.size ∧ i ≤ b.size) && compareRange a b 0 i

def checkOne (a b : Graph) (i : Nat) :=
  decide (a.size = b.size ∧ i < b.size) &&
    compareRange a b 0 i && compareRange a b (i+1) (b.size-(i+1))

structure Change (a b : Graph) (i : Nat) : Prop where
  size : a.size = b.size
  valid : i < b.size
  other : ∀ j, j ≠ i → a[j]? = b[j]?

variable {a b : Graph} {i : Nat}

theorem compareRange_iff {lo len : Nat} :
    compareRange a b lo len ↔
      ∀ j, lo ≤ j → j < lo + len → a[j]? = b[j]? := by
  simp only [compareRange,List.all_eq_true,List.mem_range',Nat.one_mul,decide_eq_true_eq]
  constructor
  · intro h j l u
    exact h j ⟨j-lo,by omega,by omega⟩
  · rintro h j ⟨u,lt,rfl⟩
    exact h _ (by omega) (by omega)

theorem checkPrefix_iff : checkPrefix a b i ↔
    i ≤ a.size ∧ i ≤ b.size ∧ ∀ j, j < i → a[j]? = b[j]? := by
  simp [checkPrefix,compareRange_iff,and_assoc]

theorem checkOne_iff : checkOne a b i ↔ Change a b i := by
  simp only [checkOne,Bool.and_eq_true,decide_eq_true_eq,compareRange_iff]
  constructor
  · rintro ⟨⟨⟨sz,lt⟩,pre⟩,post⟩
    refine ⟨sz,lt,?_⟩
    intro j ne
    by_cases e : j < i
    · exact pre j (by omega) (by omega)
    by_cases g : j < b.size
    · exact post j (by omega) (by omega)
    rw [Array.getElem?_eq_none (by omega),Array.getElem?_eq_none (by omega)]
  · intro h
    exact ⟨⟨⟨h.size,h.valid⟩,fun j _ l => h.other j (by omega)⟩,
      fun j g _ => h.other j (by omega)⟩

end Applications.Parallel.PrefixDAG.Sparse
