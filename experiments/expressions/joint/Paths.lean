import ClosedTable
import Boundary

open Lean Frontier Joint
namespace Joint

abbrev Seen := Reach (get tested) roots boundary

private theorem through {n m : Name} {a : ConstantInfo}
    (path : Seen n) (lookup : get tested n = some a)
    (edge : m ∈ children a) (admit : m ∉ boundary) : Seen m := by
  obtain ⟨c,es,h,_,e⟩ := reachable n path
  rw [lookup] at h
  cases h
  refine Reach.step path lookup e ?_ admit
  unfold edges at e
  split at e
  · cases e
    exact edge
  · contradiction

theorem supplier : Seen `SquareKit.Author.payload := by
  have start : Seen `SquareKit.Author.pushTail := .root (by decide +kernel)
  have outer : Seen `SquareKit.Author.outerTail :=
    through start LookupProof.SquareKit.Author.pushTail (by decide +kernel) (by decide +kernel)
  have inner : Seen `SquareKit.Author.innerTail :=
    through outer LookupProof.SquareKit.Author.outerTail (by decide +kernel) (by decide +kernel)
  exact through inner LookupProof.SquareKit.Author.innerTail (by decide +kernel) (by decide +kernel)

theorem target : Seen `AuthorText.user_targets := by
  have start : Seen `AuthorText.user_run := .root (by decide +kernel)
  have lower : Seen `AuthorText.user_lower :=
    through start LookupProof.AuthorText.user_run (by decide +kernel) (by decide +kernel)
  exact through lower LookupProof.AuthorText.user_lower (by decide +kernel) (by decide +kernel)

theorem refuses {t : Index} {k : Name} (h : Seen k) (e : get tested k ≠ get t k) :
    ¬ ∀ n, Seen n → Same (get tested) (get t) n := by
  intro ok
  obtain ⟨_,_,a,b,_⟩ := ok k h
  exact e (a.trans b.symm)

end Joint
