import Installed

namespace PrefixTrial
open Projects.P_Pattern LanguageWitnesses LanguageWitnesses.IndexedCompositional
open SquareKit.IndexedCompositional

/-- Replace the local used at both positions, then substitute for open leaves
and run the same memory policy from any incoming state. -/
theorem nested {M : Type} (pick : M → Bool) (step : M → Bool → M) (m : M)
    {Y : Index Bool → Type*} (n : Nat) (alt : Author.Tree token n)
    (h : Agrees (user_choose n) alt)
    (σ : ∀ k, Source k → Body Y k) (ρ : Assignment Y) :
    let start := fun t : Body Source (U,n) =>
      machine (mark pick step) (Amb U,n)
        (.mk m (Term.fold targetAlgebra ρ (t.bind σ)))
    start (user_term n) = start (localTerm alt (user_body n)) := by
  have e := instantiate (local_replace h (user_body n)) σ
  have eq := WitnessTrie.ext_lookup _ _ (e ρ)
  exact congrArg (fun trie : WitnessTrie U n =>
    machine (mark pick step) (Amb U,n) (.mk m trie)) eq

end PrefixTrial
