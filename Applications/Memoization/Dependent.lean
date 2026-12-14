import Applications.Memoization.Representation

/-! Represent a dependent function by a table of tagged entries.
Every stored value belongs to the fiber at its lookup key. -/
namespace Applications.Memoization.Representation
variable {K : Type} {R : Representation K} {A B : K → Type}

structure Dependent (R : Representation K) (A : K → Type) where
  data : R.Carrier (Sigma A)
  aligned : ∀ i, (R.lookup data i).1 = i

namespace Dependent

def lookup (t : R.Dependent A) (i : K) : A i :=
  (t.aligned i) ▸ (R.lookup t.data i).2

def tabulate (R : Representation K) (f : ∀ i, A i) : R.Dependent A where
  data := R.tabulate (fun i => Sigma.mk i (f i))
  aligned i := congrArg Sigma.fst (congrFun (R.lookup_tabulate _) i)

private theorem restore (e : Sigma A) (i : K) (h : e.1 = i) :
    Sigma.mk i (h ▸ e.2 : A i) = e := by
  subst i
  rfl

theorem tagged (t : R.Dependent A) (i : K) : Sigma.mk i (t.lookup i) = R.lookup t.data i :=
  restore _ i (t.aligned i)

theorem lookup_tabulate (R : Representation K) (f : ∀ i, A i) (i : K) :
    (tabulate R f).lookup i = f i := by
  have h := (tabulate R f).tagged i
  change Sigma.mk i _ = R.lookup (R.tabulate (fun j => Sigma.mk j (f j))) i at h
  rw [R.lookup_tabulate] at h
  exact eq_of_heq (Sigma.mk.inj h).2

theorem ext {s t : R.Dependent A} (h : ∀ i, s.lookup i = t.lookup i) : s = t := by
  have hd : s.data = t.data := by
    apply R.ext
    intro i
    rw [← s.tagged, ← t.tagged, h]
  cases s
  cases t
  cases hd
  rfl

def meaning (R : Representation K) (A : K → Type) : R.Dependent A ≃ (∀ i, A i) where
  toFun := lookup
  invFun := tabulate R
  left_inv t := ext (lookup_tabulate R t.lookup)
  right_inv f := funext (lookup_tabulate R f)

def map (f : ∀ i, A i → B i) (t : R.Dependent A) : R.Dependent B :=
  tabulate R (fun i => f i (t.lookup i))

theorem lookup_map (f : ∀ i, A i → B i) (t : R.Dependent A) (i : K) :
    (t.map f).lookup i = f i (t.lookup i) := lookup_tabulate _ _ _

theorem map_comp {C : K → Type} (g : ∀ i, B i → C i) (f : ∀ i, A i → B i)
    (t : R.Dependent A) : (t.map f).map g = t.map (fun i => g i ∘ f i) := by
  apply ext
  intro i
  rw [lookup_map, lookup_map, lookup_map]
  rfl

end Dependent
end Applications.Memoization.Representation
