import Pulse

namespace Pulse
open PrefixTrial

private theorem reset (u v : Bits) :
    (u ++ true :: v).foldl move start = v.foldl move start := by
  rw [List.foldl_append]
  rfl

private theorem resumed :
    ask (run ⟨3, [false], []⟩) [false, false] = some (some ⟨false, [1, 1], 1⟩) := by
  rw [law, expected, answer_exact]
  decide

private theorem rejected :
    ask (run ⟨3, [true], []⟩) [false, false] = some none := by
  rw [law, expected, answer_exact]
  decide

private theorem exhausted :
    ask (run ⟨2, [false], []⟩) [false, false] = none := by
  rw [law, expected, answer_exact]
  decide

open LanguageWitnesses.IndexedCompositional SquareKit.IndexedCompositional

private def marked {n : Nat} (body : Body Source (U,n)) :=
  machine (LanguageWitnesses.mark choose move) _
    (.mk start (Term.fold targetAlgebra unfold body))

/-- Substitute outside the original binding and inside the alternative binding.
The ambient substitutions may themselves differ at every free variable. -/
private theorem nested (n : Nat) (alt : Body Source (T,n)) (same : Agrees (packet n) alt)
    (σ τ : ∀ k : Index Bool, Source k → Body Source k)
    (agree : ∀ k x, Agrees (σ k x) (τ k x)) :
    marked ((expression n).bind σ) =
      marked (localTerm (alt.bind τ) ((repeatLast n).bind (lift τ))) := by
  rw [← local_bind]
  have first := instantiate (local_replace same (repeatLast n)) σ
  have second := replace (localTerm alt (repeatLast n)) σ τ agree
  have eq : Term.fold targetAlgebra unfold ((expression n).bind σ) =
      Term.fold targetAlgebra unfold ((localTerm alt (repeatLast n)).bind τ) :=
    LanguageWitnesses.WitnessTrie.ext_lookup _ _ fun w h =>
      (first unfold w h).trans (second unfold w h)
  unfold marked
  rw [eq]

private theorem replacement (n : Nat) (alt : Body Source (T,n)) (same : Agrees (packet n) alt) :
    compiled choose move start n = marked (localTerm alt (repeatLast n)) := by
  have eq := nested n alt same (fun _ => Term.leaf) (fun _ => Term.leaf)
    (fun _ _ _ _ _ => rfl)
  rw [← local_bind, Term.bind_leaf, Term.bind_leaf] at eq
  exact eq

end Pulse
