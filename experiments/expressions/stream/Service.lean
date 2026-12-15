import Recover

namespace PrefixTrial
open LanguageWitnesses LanguageDerivatives

structure Request where
  budget : Nat
  prefixBits : Bits
  suffixBits : Bits

abbrev Rest (r : Request) :=
  WitnessTrie.Answers (derivativeWord (witnessLanguage grammar) r.prefixBits)
    (r.budget - r.prefixBits.length)

abbrev Result := Σ r : Request, Option (Rest r)

def deliver (t : ∀ n, WitnessTrie (witnessLanguage grammar) n) (r : Request) : Result :=
  ⟨r,(t r.budget).continueWith r.prefixBits⟩

abbrev Selection := ∀ w, Exact w

def fromStart (f : Selection) (r : Request) : Result :=
  ⟨r, if r.prefixBits.length ≤ r.budget then
    some (fun v _ => f (r.prefixBits ++ v)) else none⟩

theorem correct (t : ∀ n, WitnessTrie (witnessLanguage grammar) n)
    (f : Selection) (h : ∀ n w hw, (t n).lookup w hw = f w) (r : Request) :
    deliver t r = fromStart f r := by
  unfold deliver fromStart
  by_cases fit : r.prefixBits.length ≤ r.budget
  · rw [WitnessTrie.resume_exact _ _ fit, ite_eq_left fit]
    exact congrArg (fun a : Rest r => Sigma.mk (β := fun s => Option (Rest s)) r (some a))
      (funext fun _ => funext fun _ => h _ _ _)
  · rw [ite_eq_right fit, (WitnessTrie.exhausted _ _).mpr (Nat.lt_of_not_le fit)]

def decideWord {M : Type} (pick : M → Bool) (step : M → Bool → M) (m : M) : Selection :=
  fun w => choose (pick (w.foldl step m)) ((compileProofParser sequence).parse w)

theorem delivered {M : Type} (pick : M → Bool) (step : M → Bool → M) (m : M) (r : Request) :
    deliver (compiled pick step m) r = fromStart (decideWord pick step m) r :=
  correct _ _ (selection pick step m) r

def ask (answer : Result) (v : Bits) : Option (Option Record) := do
  let f ← answer.2
  if h : v.length ≤ answer.1.budget - answer.1.prefixBits.length then
    some (inspect (f v h))
  else none

theorem answer_exact (f : Selection) (r : Request) (v : Bits) :
    ask (fromStart f r) v =
      if r.prefixBits.length + v.length ≤ r.budget then
        some (inspect (f (r.prefixBits ++ v)))
      else none := by
  by_cases e : r.prefixBits.length ≤ r.budget
  · have eq : v.length ≤ r.budget - r.prefixBits.length ↔ r.prefixBits.length + v.length ≤ r.budget := by omega
    by_cases fits : v.length ≤ r.budget - r.prefixBits.length
    · simp [fromStart, ask, e, Option.bind, fits, eq.mp fits]
    · simp [fromStart, ask, e, Option.bind, fits, mt eq.mpr fits]
  · have large : ¬r.prefixBits.length + v.length ≤ r.budget := by omega
    simp [fromStart, ask, e, large]

end PrefixTrial
