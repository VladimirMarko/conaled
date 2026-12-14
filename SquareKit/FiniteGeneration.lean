import SquareKit.FinitaryTerm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card

/-! Finite closure under a finite family of finitary operations.
The search stops at a fixed point or after at most one strict increase
per missing element. Operation trees give independent membership evidence. -/
namespace SquareKit.FiniteGeneration

universe u v
variable {O : Type u} {X : Type v} {arity : O → Nat}
variable (act : (o : O) → (Fin (arity o) → X) → X)

def Closed (s : Set X) : Prop :=
  ∀ o (v : Fin (arity o) → X), (∀ i, v i ∈ s) → act o v ∈ s

variable [Fintype O] [DecidableEq X]

def next (s : Finset X) : Finset X :=
  s ∪ Finset.univ.biUnion fun o =>
    (Finset.univ : Finset (Fin (arity o) → ↥s)).image fun v => act o (fun i => v i)

theorem subset_next (s : Finset X) : s ⊆ next act s :=
  Finset.subset_union_left

theorem step (s : Finset X) (t : Set X) (h : (s : Set X) ⊆ t) (k : Closed act t) :
    (next act s : Set X) ⊆ t := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact h hx
  obtain ⟨o,_,ho⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ho
  exact k o _ fun i => h (v i).property

theorem closed_of_fixed (s : Finset X) (h : next act s = s) : Closed act s := by
  intro o v hv
  change act o v ∈ s
  rw [← h]
  apply Finset.mem_union_right
  exact Finset.mem_biUnion.mpr ⟨o,Finset.mem_univ _,
    Finset.mem_image.mpr ⟨fun i => ⟨v i,hv i⟩, Finset.mem_univ _, rfl⟩⟩

def expand (s : Finset X) : Nat → Finset X
  | 0 => s
  | n+1 => let t := next act s
           if t = s then s else expand t n

variable [Fintype X]

theorem stable (s : Finset X) (n : Nat) (h : Fintype.card X ≤ s.card + n) :
    Closed act (expand act s n) := by
  induction n generalizing s with
  | zero =>
    apply closed_of_fixed
    have b := Finset.card_le_univ (next act s)
    exact (Finset.eq_of_subset_of_card_le (subset_next act s) (by omega)).symm
  | succ n ih =>
    simp only [expand]
    split
    · exact closed_of_fixed _ _ ‹_›
    · rename_i ne
      have k := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨subset_next act s,Ne.symm ne⟩)
      apply ih
      omega

/-- The least closed superset, including outputs of nullary operations. -/
def generate (s : Finset X) : Finset X :=
  expand act s (Fintype.card X - s.card)

theorem closed (s : Finset X) : Closed act (generate act s) :=
  stable act s _ (by omega)

omit [Fintype X] in
theorem subset_expand (s : Finset X) (n : Nat) : s ⊆ expand act s n := by
  induction n generalizing s with
  | zero => exact fun _ h => h
  | succ n ih =>
    simp only [expand]
    split
    · exact fun _ h => h
    · exact Finset.Subset.trans (subset_next act s) (ih _)

theorem subset_generate (s : Finset X) : s ⊆ generate act s :=
  subset_expand act s _

theorem least (s : Finset X) (t : Set X) (k : Closed act t) :
    (generate act s : Set X) ⊆ t ↔ (s : Set X) ⊆ t := by
  constructor
  · intro h x hx
    exact h (subset_generate act s hx)
  · intro h
    unfold generate
    generalize Fintype.card X - s.card = n
    induction n generalizing s with
    | zero => exact h
    | succ n ih =>
      simp only [expand]
      split
      · exact h
      · exact ih _ (step act s t h k)

/-- An explanation may use any finite tree of operations with the given leaves. -/
theorem mem_iff (s : Finset X) (x : X) :
    x ∈ generate act s ↔
      ∃ a : FinitaryTerm O arity ↥s, a.fold act Subtype.val = x := by
  constructor
  · let t : Set X := {y | ∃ a : FinitaryTerm O arity ↥s, a.fold act Subtype.val = y}
    have k : Closed act t := by
      intro o v hv
      choose a ha using hv
      exact ⟨.node o a,congrArg (act o) (funext ha)⟩
    exact fun h => (least act s t k).mpr (fun y hy => ⟨.leaf ⟨y,hy⟩,rfl⟩) h
  · rintro ⟨a,rfl⟩
    induction a with
    | leaf z => exact subset_generate act s z.property
    | node o v ih => exact closed act s o _ ih

end SquareKit.FiniteGeneration
