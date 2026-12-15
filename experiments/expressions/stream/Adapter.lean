import Consumer

namespace PrefixTrial.Author
open LanguageWitnesses LanguageWitnesses.IndexedCompositional IndexedParserCompositionExamples
open LanguageDerivatives SquareKit.IndexedCompositional

abbrev Pattern := Regex Bool
abbrev Tree (p : Pattern) (n : Nat) := Body Source (witnessLanguage p,n)
abbrev Inside (p q : Pattern) (n : Nat) :=
  Body (More (witnessLanguage p,n) Source) (witnessLanguage q,n)

def empty (n : Nat) : Tree .epsilon n := .leaf .epsilon
def literal (x : Bool) (n : Nat) : Tree (.char x) n := .leaf (.atom x)
def bound (p : Pattern) (n : Nat) : Inside p p n := .leaf .newest

def sourceOf {p : Pattern} {n : Nat} (t : Tree p n) :=
  Term.fold sourceAlgebra (fun _ x => x) t

def ExactTree (p : Pattern) (t : ∀ n, Tree p n) :=
  ∀ n, sourceOf (p := p) (t n) = compileProofParser p

def build {M : Type} (pick : M → Bool) (step : M → Bool → M) (start : M)
    (t : ∀ n, Tree sequence n) (n : Nat) : WitnessTrie (witnessLanguage grammar) n :=
  machine (mark pick step) _ (.mk start (Term.fold targetAlgebra unfold (t n)))

theorem sound {M : Type} (pick : M → Bool) (step : M → Bool → M) (start : M)
    (t : ∀ n, Tree sequence n) (exactTree : ExactTree sequence t) (r : Request) :
    deliver (build pick step start t) r = fromStart (decideWord pick step start) r := by
  have e : build pick step start t = compiled pick step start := by
    funext n
    have same : Term.fold targetAlgebra unfold (t n) = parsed n := by
      rw [parsed_exact, recovered_tree]
      exact congrArg (fun x => WitnessTrie.unfold x n) (exactTree n)
    unfold build compiled
    rw [same]
  rw [e,delivered]

end PrefixTrial.Author
