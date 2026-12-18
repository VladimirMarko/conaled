import SquareKit.RelationalRefinement
import SquareKit.Relations

/-! Amortized refinement of compiled tail calls. One physical transition
represents zero or one logical transitions. A pending run spends its whole
budget. A completed run may leave fuel unused. -/
namespace PartialLoop
open SelectedFixedPoint
variable {S T U A : Type} {a : Body S A S} {b : Body T A T} {c : Body U A U}
  {f : T → S} {g : U → T} {φ : T → Nat} {ψ : U → Nat} {k l : Nat}

/-- Project an observation at physical time n, retaining the credit of
the suspended implementation for its next invocation. -/
def Accounts (a : Body S A S) (f : T → S) (φ : T → Nat) (k : Nat)
    (t : T) (n : Nat) (z : A ⊕ T) : Prop :=
  ∃ m ≤ n, Sum.map id f z = run a m (.inr (f t)) ∧
    ∀ u, z = .inr u → n + φ u ≤ φ t + k * m

def BoundedRefinement (b : Body T A T) (a : Body S A S) (f : T → S)
    (φ : T → Nat) (k : Nat) : Prop :=
  ∀ t n, Accounts a f φ k t n (run b n (.inr t))

namespace BoundedRefinement

/-- The ordinary representation graph with its determined potential. -/
def Graph (f : T → S) (φ : T → Nat) (t : T) (s : S) (p : Nat) : Prop :=
  (Relational.graph ⟨T,S,f⟩).Rel t s ∧ φ t = p

theorem accounts_iff {t : T} {n : Nat} {z : A ⊕ T} :
    Accounts a f φ k t n z ↔ ∃ m ≤ n,
      Matches (Graph f φ) k (φ t) n m z (run a m (.inr (f t))) := by
  unfold Accounts
  apply exists_congr
  intro m
  apply and_congr_right
  intro _
  cases z <;> cases run a m (.inr (f t)) <;>
    simp [Matches, Graph, Relational.graph]

theorem graph_iff :
    BoundedRefinement b a f φ k ↔ RelRefinement b a (Graph f φ) k := by
  constructor
  · rintro h t _ _ ⟨rfl,rfl⟩ n
    exact accounts_iff.mp (h t n)
  · intro h t n
    exact accounts_iff.mpr (h (t := t) ⟨rfl,rfl⟩ n)

theorem of_step (h : ∀ t, Accounts a f φ k t 1 (denote b t)) :
    BoundedRefinement b a f φ k := by
  apply graph_iff.mpr
  apply RelRefinement.of_step
  rintro t _ _ ⟨rfl,rfl⟩
  exact accounts_iff.mp (h t)

theorem comp (outer : BoundedRefinement c b g ψ l)
    (inner : BoundedRefinement b a f φ k) :
    BoundedRefinement c a (f ∘ g) (fun u => ψ u + l * φ (g u)) (l*k) := by
  rw [graph_iff] at outer inner ⊢
  have eq : RelRefinement.Via (Graph g ψ) (Graph f φ) l =
      Graph (f ∘ g) (fun u => ψ u + l * φ (g u)) := by
    funext u s p
    apply propext
    constructor
    · rintro ⟨_,_,_,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩
      exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨g u, ψ u, φ (g u), ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, rfl⟩
  rw [← eq]
  exact outer.comp inner

theorem sessions (h : BoundedRefinement b a f φ k) (t : T) (ns : List Nat) :
    Accounts a f φ k t ns.sum
      (ns.foldl (fun z n => run b n z) (.inr t)) := by
  rw [cuts]
  exact h t _

/-- A pending run cannot stutter forever. -/
theorem progress (h : BoundedRefinement b a f φ k) (t u : T) (n : Nat)
    (pending : run b n (.inr t) = .inr u) (long : φ t < n) :
    ∃ m ≤ n, 0 < m ∧ run a m (.inr (f t)) = .inr (f u) := by
  obtain ⟨m, hm, pos, _, _, e, ⟨rfl,rfl⟩, _⟩ :=
    (graph_iff.mp h).progress (t := t) (s := f t) ⟨rfl,rfl⟩ pending long
  exact ⟨m, hm, pos, e⟩

theorem deadline (h : BoundedRefinement b a f φ k) (rate : 0 < k)
    (t : T) (n : Nat) (x : A) (done : run a n (.inr (f t)) = .inl x) :
    run b (φ t + k*n) (.inr t) = .inl x :=
  (graph_iff.mp h).deadline ⟨rfl,rfl⟩ rate n x done

theorem selected (h : BoundedRefinement b a f φ k) (rate : 0 < k) (t : T) (x : A) :
    x ∈ solution (operator (denote b)) t ↔ x ∈ solution (operator (denote a)) (f t) :=
  (graph_iff.mp h).selected ⟨rfl,rfl⟩ rate x

end BoundedRefinement
end PartialLoop
