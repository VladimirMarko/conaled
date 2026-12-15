import Applications.Parallel.PrefixRewire

/-! Only disconnect disappearing users. A retained source may still
list the same gate twice, as in the original directory. -/
namespace Applications.Parallel.PrefixDAG.Sparse
open Search

/-- The distinct source keys of x absent from y. -/
def missing (x y : Gate) :=
  let l := source x.left
  let r := source x.right
  let fresh := fun k => if k = source y.left ∨ k = source y.right then none else k
  (fresh l,if l = r then none else fresh r)

theorem missing_iff (x y : Gate) (k : Nat) :
    ((missing x y).1 = some k ∨ (missing x y).2 = some k) ↔
      Uses x k ∧ ¬Uses y k := by
  simp only [missing,Uses]
  grind

def delta (d : Users) (i : Nat) (x y : Gate) :=
  let out := missing x y
  let ins := missing y x
  let e := unlink (unlink d i out.1) i out.2
  link (link e i ins.1) i ins.2

theorem Exact.delta {a b : Graph} {i : Nat} {d : Users} {x y : Gate}
    (h : Exact a d) (c : Change a b i) (u : a[i]? = some x) (v : b[i]? = some y) :
    Exact b (Sparse.delta d i x y) := by
  intro k j
  simp only [Sparse.delta,mem_link,mem_unlink,h k j]
  by_cases e : j = i
  · subst j
    simp only [u,v,Option.some.injEq]
    have := missing_iff x y k
    have := missing_iff y x k
    grind
  · simp [e,c.other j e]

end Applications.Parallel.PrefixDAG.Sparse
