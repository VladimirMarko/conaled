import Consumer
import PolicyTest

namespace PulseReference
open PrefixTrial LanguageWitnesses LanguageDerivatives

/-- Count the final run directly on the whole word, without using a policy machine. -/
def trailing (w : Bits) := (w.reverse.takeWhile (! ·)).length

def phase (w : Bits) := trailing w % 3

def selected (test : Bits → Bool) : Selection :=
  fun w => choose (test w) ((compileProofParser sequence).parse w)

def intended := selected (fun w => phase w == 1)

def run := fromStart intended

/-- A single pulse after each reset, with no further pulses in the run. -/
def wrong := selected (fun w => trailing w == 1)

theorem recognition (w : Bits) :
    (intended w).test = (wrong w).test :=
  (selected_recognition grammar _ _).trans (selected_recognition grammar _ _).symm

def visibleCase : Request := ⟨3, [false], [false,false]⟩
def hiddenCase : Request := ⟨4, [false,false], [false,false]⟩

theorem visible_result :
    ask (run visibleCase) [] = some (some ⟨true,[],1⟩) ∧
    ask (run visibleCase) visibleCase.suffixBits = some (some ⟨false,[1,1],1⟩) := by decide

theorem visible_wrong :
    ask (fromStart wrong visibleCase) [] = ask (run visibleCase) [] ∧
    ask (fromStart wrong visibleCase) visibleCase.suffixBits = ask (run visibleCase) visibleCase.suffixBits := by
  decide

theorem hidden_result :
    ask (run hiddenCase) [] = some (some ⟨false,[1],1⟩) ∧
    ask (run hiddenCase) hiddenCase.suffixBits = some (some ⟨true,[1,1,1],1⟩) := by decide

theorem hidden_wrong :
    ask (fromStart wrong hiddenCase) [] = ask (run hiddenCase) [] ∧
    ask (fromStart wrong hiddenCase) hiddenCase.suffixBits = some (some ⟨false,[1,1,1],1⟩) := by
  decide

theorem hidden_separates :
    ask (run hiddenCase) hiddenCase.suffixBits ≠ ask (fromStart wrong hiddenCase) hiddenCase.suffixBits := by
  rw [hidden_result.2, hidden_wrong.2]
  decide

theorem budget_controls :
    ask (run ⟨1,[false],[]⟩) [] = some (some ⟨true,[],1⟩) ∧
    ask (run ⟨1,[false],[]⟩) [true] = none ∧
    ask (run ⟨2,[false],[]⟩) [true] = some none ∧
    ask (run ⟨1,[false,false],[]⟩) [] = none ∧
    ask (run ⟨1,[true],[]⟩) [] = some none := by decide

/-- Two histories with the same current side have different next sides.
The suffix is chosen after obtaining the answer, independently of the display. -/
theorem memory :
    ask (run ⟨3,[],[]⟩) [] = some (some ⟨false,[],0⟩) ∧
    ask (run ⟨3,[false,false],[]⟩) [] = some (some ⟨false,[1],1⟩) ∧
    ask (run ⟨3,[],[]⟩) [false] = some (some ⟨true,[],1⟩) ∧
    ask (run ⟨3,[false,false],[]⟩) [false] = some (some ⟨false,[1,1],1⟩) := by decide

def next (q : Nat) (b : Bool) := if b then 0 else (q + 1) % 3

theorem phase_snoc (w : Bits) (b : Bool) :
    phase (w ++ [b]) = next (phase w) b := by
  cases b <;> simp [phase, trailing, next]

theorem reset_control : phase [false,false,true,false] = 1 := by decide

/-- A coordinator can compare any representation using just a local invariant. -/
theorem agreement {M : Type} (pick : M → Bool) (step : M → Bool → M) (start : M)
    (R : M → Nat → Prop) (initial : R start 0)
    (update : ∀ m q, R m q → ∀ b, R (step m b) (next q b))
    (read : ∀ m q, R m q → pick m = (q == 1)) :
    decideWord pick step start = intended := by
  have reaches (w : Bits) : R (w.foldl step start) (phase w) := by
    induction w using List.reverseRecOn with
    | nil => exact initial
    | append_singleton w b ih =>
      rw [phase_snoc, List.foldl_append]
      exact update _ _ ih b
  funext w
  unfold decideWord intended selected
  rw [read _ _ (reaches w)]

theorem wrong_machine :
    decideWord (fun n : Nat => n == 1) (fun n b => if b then 0 else n + 1) 0 = wrong := by
  funext w
  have e : w.foldl (fun n b => if b then 0 else n + 1) 0 = trailing w := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w b ih =>
      rw [List.foldl_append, ih]
      cases b <;> simp [trailing]
  unfold decideWord wrong selected
  rw [e]

/-- Three distinct policy states are forced even if only exact answers on
accepted words are observable. -/
theorem distinct {M : Type} (pick : M → Bool) (step : M → Bool → M) (start : M)
    (same : decideWord pick step start = intended) :
    start ≠ step start false ∧ start ≠ step (step start false) false ∧
      step start false ≠ step (step start false) false := by
  have tag (w : Bits) (accepted : ((compileProofParser sequence).parse w).test = true) :
      pick (w.foldl step start) = (phase w == 1) := by
    have e := congrFun same w
    unfold decideWord intended selected at e
    exact (choose_eq _ _ _).mp e accepted
  let f := fun m => step m false
  have p0 : pick start = false := tag [] rfl
  have p1 : pick (f start) = true := tag [false] rfl
  have p2 : pick (f (f start)) = false := tag [false,false] rfl
  have p3 : pick (f (f (f start))) = false := tag [false,false,false] rfl
  exact ⟨fun h => Bool.false_ne_true (p0.symm.trans ((congrArg pick h).trans p1)),
         fun h => Bool.false_ne_true (p3.symm.trans ((congrArg (pick ∘ f) h.symm).trans p1)),
         fun h => Bool.false_ne_true (p2.symm.trans ((congrArg pick h.symm).trans p1))⟩

end PulseReference
