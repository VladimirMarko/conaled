import Scope

namespace PrefixTrial
open LanguageWitnesses LanguageWitnesses.IndexedCompositional IndexedParserCompositionExamples
open LanguageDerivatives

def token : Regex Bool := .plus .epsilon (.char false)
def sequence : Regex Bool := .comp (.star token) token
def grammar : Regex Bool := .plus sequence sequence

abbrev T := witnessLanguage token
abbrev U := witnessLanguage sequence

def packet (n : Nat) : Body Source (T,n) :=
  unionTerm (.leaf .epsilon) (.leaf (.atom false))

def repeatLast (n : Nat) : Body (More (T,n) Source) (U,n) :=
  concatTerm (starTerm (.leaf .newest)) (.leaf .newest)

def expression (n : Nat) : Body Source (U,n) := localTerm (packet n) (repeatLast n)

def parsed (n : Nat) := SquareKit.IndexedCompositional.Term.fold targetAlgebra unfold (expression n)

theorem parsed_exact (n : Nat) :
    parsed n = WitnessTrie.unfold (compileProofParser sequence) n :=
  recovered_tree (expression n)

def compiled {M : Type} (pick : M → Bool) (step : M → Bool → M) (m : M) (n : Nat) :
    WitnessTrie (witnessLanguage grammar) n :=
  machine (mark pick step) _ (.mk m (parsed n))

theorem selection {M : Type} (pick : M → Bool) (step : M → Bool → M) (m : M) (n : Nat)
    (w : List Bool) (h : w.length ≤ n) :
    (compiled pick step m n).lookup w h =
      choose (pick (w.foldl step m)) ((compileProofParser sequence).parse w) := by
  unfold compiled
  exact (machine_lookup (mark pick step) (.mk m (parsed n)) w h).trans
    ((read_mark pick step m (parsed n) w h).trans
      (congrArg (choose (pick (w.foldl step m))) (by rw [parsed_exact, WitnessTrie.lookup_unfold])))

end PrefixTrial
