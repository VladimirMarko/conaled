import Applications.Parallel.PrefixRefresh
import Applications.Parallel.PrefixSlots
import Applications.Search.PositiveTrie.Counted

/-! Split immutable gate instructions from replaceable cached measures. -/
namespace Applications.Parallel.PrefixDAG.Sparse
open Search

structure Gate where
  rank : Nat
  left : Port rank
  right : Port rank

abbrev Graph := Array Gate

def graph : Network n → Graph
  | .empty => #[]
  | .push w l r => (graph w).push ⟨_,l,r⟩

theorem size_graph (w : Network n) : (graph w).size = n := by
  induction w with
  | empty => rfl
  | push _ _ _ ih => rw [graph,Array.size_push,ih]

def Ranked (g : Graph) := ∀ {i : Nat} {c : Gate}, g[i]? = some c → c.rank = i

theorem ranked (w : Network n) : Ranked (graph w) := by
  induction w with
  | empty => intro i c h; simp [graph] at h
  | push w l r ih =>
    intro i c h
    rw [graph,Array.getElem?_push,size_graph] at h
    split at h
    · cases h; exact Eq.symm (by assumption)
    · exact ih h

abbrev Store (M : Type) := PositiveTrie.Table (Measure M)

variable {M : Type} [Monoid M] (seed : Nat → Measure M) (t : Store M)

def value : Port n → Measure M
  | .one => ⟨0,1⟩
  | .input i => seed i
  | .gate i => PositiveTrie.get t i.val

def eval (c : Gate) := combine (value seed t c.left) (value seed t c.right)

def Fixed (g : Graph) :=
  ∀ ⦃i : Nat⦄ ⦃c : Gate⦄, g[i]? = some c → PositiveTrie.get t i = eval seed t c

def Gate.fill (c : Gate) (m : Measure M) : Row M := ⟨c.rank,c.left,c.right,m⟩

def Agrees (w : Network n) :=
  ∀ i : Nat, (index seed w)[i]? =
    (graph w)[i]?.map fun c => c.fill (PositiveTrie.get t i)

variable {seed t}

theorem Agrees.read {w : Network n} (ok : Agrees seed t w) (p : Port k) (hk : k ≤ n) :
    read seed (index seed w) p = value seed t p := by
  cases p with
  | input | one => rfl
  | gate i =>
    have h := Array.getElem?_eq_getElem (xs := graph w)
      (show i.val < (graph w).size by rw [size_graph]; exact i.isLt.trans_le hk)
    simp [PrefixDAG.read,ok i.val,h,value,Gate.fill]

theorem fixed_iff (w : Network n) : Fixed seed t (graph w) ↔ Agrees seed t w := by
  induction w with
  | empty =>
    simp [Fixed,Agrees,index,graph]
  | @push n w l r ih =>
    constructor
    · intro h
      have pre : Fixed seed t (graph w) := by
        intro i c hit
        apply h (c := c)
        rw [graph,Array.getElem?_push,ite_eq_right (Nat.ne_of_lt
          (Array.getElem?_eq_some_iff.mp hit).choose),hit]
      have ok := ih.mp pre
      intro i
      rw [index,Array.getElem?_push,size_index,graph,Array.getElem?_push,size_graph]
      split
      · subst i
        have last := h (i := n) (c := ⟨n,l,r⟩) (by
          rw [graph,Array.getElem?_push,size_graph,ite_eq_left rfl])
        rw [ok.read l le_rfl,ok.read r le_rfl,last]
        rfl
      · exact ok i
    · intro h
      have ok : Agrees seed t w := by
        intro i
        by_cases lt : i < n
        · have e := h i
          rw [index,Array.getElem?_push,size_index,graph,Array.getElem?_push,size_graph,
            ite_eq_right lt.ne,ite_eq_right lt.ne] at e
          exact e
        · rw [Array.getElem?_eq_none (by rw [size_index]; omega),
            Array.getElem?_eq_none (by rw [size_graph]; omega)]
          rfl
      intro i c hit
      rw [graph,Array.getElem?_push,size_graph] at hit
      split at hit
      · subst i
        cases hit
        have e := h n
        rw [index,Array.getElem?_push,size_index,graph,Array.getElem?_push,size_graph,
          ite_eq_left rfl,ite_eq_left rfl,ok.read l le_rfl,ok.read r le_rfl] at e
        exact (congrArg Row.data (Option.some.inj e)).symm
      · exact ih.mpr ok hit

/-- Keys zero and one are the two external slots. Gates start at two.
The identity port has no incoming wire. -/
def source : Port n → Option Nat
  | .one => none
  | .input i => some (if i = 0 then 0 else 1)
  | .gate i => some (i.val+2)

def Uses (c : Gate) (k : Nat) := source c.left = some k ∨ source c.right = some k

theorem Uses.lt {c : Gate} {k : Nat} (h : Uses c k) : k < c.rank + 2 := by
  have aux (p : Port c.rank) (e : source p = some k) : k < c.rank + 2 := by
    cases p <;> simp [source] at e <;> (try split_ifs at e) <;> omega
  exact h.elim (aux c.left) (aux c.right)

theorem eval_set (seed : Nat → Measure M) (t : Store M) (c : Gate) (i : Nat)
    (v : Measure M) (h : ¬ Uses c (i+2)) :
    eval seed (PositiveTrie.set t i v) c = eval seed t c := by
  have aux (p : Port c.rank) (ne : source p ≠ some (i+2)) :
      value seed (PositiveTrie.set t i v) p = value seed t p := by
    cases p with
    | one | input => rfl
    | gate j =>
      have neq : i ≠ j.val := by intro eq; exact ne (by simp [source,eq])
      simp only [value,PositiveTrie.get_set,ite_eq_right neq]
  exact congrArg₂ combine (aux _ (fun e => h (.inl e))) (aux _ (fun e => h (.inr e)))

def load (seed : Nat → Measure M) : Network n → Store M
  | .empty => PositiveTrie.empty ⟨0,1⟩
  | @Network.push k w l r =>
    let old := load seed w
    PositiveTrie.set old k (eval seed old ⟨_,l,r⟩)

theorem fixed_load (seed : Nat → Measure M) (w : Network n) :
    Fixed seed (load seed w) (graph w) := by
  induction w with
  | empty => intro i c hit; simp [graph] at hit
  | @push n w l r ih =>
    intro i c hit
    rw [graph,Array.getElem?_push,size_graph] at hit
    rw [load,PositiveTrie.get_set]
    split at hit
    · subst i
      cases hit
      rw [ite_eq_left rfl,eval_set]
      exact fun h => Nat.lt_irrefl _ h.lt
    · rename_i ne
      rw [ite_eq_right (Ne.symm ne),eval_set]
      · exact ih hit
      · have lt := (Array.getElem?_eq_some_iff.mp hit).choose
        rw [size_graph] at lt
        intro bad
        have u := bad.lt
        rw [ranked w hit] at u
        omega

end Applications.Parallel.PrefixDAG.Sparse
