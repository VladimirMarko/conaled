import Resume
import Applications.Languages.IndexedCompositional

namespace LanguageWitnesses.IndexedCompositional
open SquareKit.IndexedCompositional
universe u v w z
variable {α : Type u} {X : Index α → Type v} {Y : Index α → Type w} {Z : Index α → Type z}

abbrev Assignment (X : Index α → Type v) := ∀ j, X j → Target j
abbrev Body (X : Index α → Type v) (j : Index α) := Term signature X j

def Agrees {j : Index α} (lhs rhs : Body X j) :=
  ∀ (ρ : Assignment X) w (h : w.length ≤ j.2),
    (Term.fold targetAlgebra ρ lhs).lookup w h =
    (Term.fold targetAlgebra ρ rhs).lookup w h

theorem replace {j : Index α} (context : Body X j)
    (lhs rhs : ∀ k, X k → Body Y k)
    (same : ∀ k x, Agrees (lhs k x) (rhs k x)) :
    Agrees (context.bind lhs) (context.bind rhs) := by
  intro ρ w h
  have eq : (fun k x => Term.fold targetAlgebra ρ (lhs k x)) =
      (fun k x => Term.fold targetAlgebra ρ (rhs k x)) := by
    funext k x
    exact WitnessTrie.ext_lookup _ _ (same k x ρ)
  rw [Term.fold_bind, Term.fold_bind, eq]

theorem instantiate {j : Index α} {lhs rhs : Body X j} (same : Agrees lhs rhs)
    (σ : ∀ k, X k → Body Z k) :
    Agrees (lhs.bind σ) (rhs.bind σ) := by
  intro ρ w h
  rw [Term.fold_bind, Term.fold_bind]
  exact same _ w h

end LanguageWitnesses.IndexedCompositional
