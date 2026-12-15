import Applications.Parallel.PrefixStore

/-! A reverse directory records both input arcs of every gate.
Repeated arcs are retained and handled by the pending set. -/
namespace Applications.Parallel.PrefixDAG.Sparse
open Search

abbrev Users := PositiveTrie.Table (List Nat)

def link (d : Users) (i : Nat) : Option Nat → Users
  | none => d
  | some k => PositiveTrie.set d k (i :: PositiveTrie.get d k)

def register (d : Users) (c : Gate) :=
  link (link d c.rank (source c.left)) c.rank (source c.right)

def directory (g : Graph) : Users :=
  g.foldl register (PositiveTrie.empty [])

theorem mem_link (d : Users) (i k j : Nat) (p : Option Nat) :
    j ∈ PositiveTrie.get (link d i p) k ↔
      (j = i ∧ p = some k) ∨ j ∈ PositiveTrie.get d k := by
  cases p with
  | none => simp [link]
  | some n =>
    by_cases eq : n = k <;> simp [link,eq]

private theorem mem_fold (cs : List Gate) (d : Users) (k i : Nat) :
    i ∈ PositiveTrie.get (cs.foldl register d) k ↔
      (∃ c ∈ cs, c.rank = i ∧ Uses c k) ∨ i ∈ PositiveTrie.get d k := by
  induction cs generalizing d with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons,ih,register,mem_link,mem_link]
    simp only [List.mem_cons,Uses]
    grind

def Exact (g : Graph) (d : Users) :=
  ∀ k i, i ∈ PositiveTrie.get d k ↔ ∃ c, g[i]? = some c ∧ Uses c k

variable {g : Graph} {d : Users}

theorem Ranked.exact (h : Ranked g) : Exact g (directory g) := by
  intro k i
  rw [directory,← Array.foldl_toList,mem_fold]
  simp only [PositiveTrie.get_empty,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨c,m,rfl,u⟩
    obtain ⟨j,e⟩ := List.mem_iff_getElem?.mp m
    rw [Array.getElem?_toList] at e
    exact ⟨c,h e ▸ e,u⟩
  · rintro ⟨c,e,u⟩
    exact ⟨c,List.mem_iff_getElem?.mpr ⟨i,by rw [Array.getElem?_toList,e]⟩,h e,u⟩

theorem Exact.later (h : Exact g d) (hg : Ranked g) {k i : Nat}
    (hi : i ∈ PositiveTrie.get d k) : k < i+2 ∧ i < g.size := by
  obtain ⟨c,e,u⟩ := (h k i).mp hi
  exact ⟨by rw [← hg e]; exact u.lt,(Array.getElem?_eq_some_iff.mp e).choose⟩

end Applications.Parallel.PrefixDAG.Sparse
