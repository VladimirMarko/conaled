import SquareKit.RelationalRealization
import Applications.Intervals.HigherOrder

/-! The existing interval compiler, with its original all-input enclosure
contract, through erased, indexed and direct callers. -/
namespace IntervalAnalysis.RealizationExamples
open CategoricalCompiler Relational
open SquareKit.ExecutableRealization (Realization)
open SquareKit.RelationalRealization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable def chosen {α : Type} (x : α) : α :=
  Classical.choose (show ∃ y, y = x from ⟨x, rfl⟩)

@[simp] theorem chosen_eq {α : Type} (x : α) : chosen x = x :=
  Classical.choose_spec (show ∃ y, y = x from ⟨x, rfl⟩)

/-- The original compiler theorem discharges the primitive boundary for every
term, including functions, sums and captured environments. -/
noncomputable def model {Γ a} (t : Term HigherOrder.Prim Γ a) :
    RelSquare (STLCRelations.object representation (context Γ))
      (STLCRelations.object representation a) where
  impl := (HigherOrder.compile t).impl
  spec ρ := chosen (eval HigherOrder.meaning t ρ)
  preserves h := by simpa using HigherOrder.compile_contains t h

def selected {Γ a} (t : Term HigherOrder.Prim Γ a) :
    Top (STLCRelations.object representation (context Γ))
      (STLCRelations.object representation a) :=
  ofMaps (HigherOrder.compile t).impl (Erased.mk (fun ρ => chosen (eval HigherOrder.meaning t ρ)))
    (by intro r s h; simpa using HigherOrder.compile_contains t h)

theorem selected_recover {Γ a} (t : Term HigherOrder.Prim Γ a) :
    (selected t).recover = model t := by
  simp only [selected, ofMaps, Realization.recover, Erased.out_mk]
  rfl

/-- Whole-model recovery, not merely agreement on represented semantic inputs. -/
theorem model_eq_original {Γ a} (t : Term HigherOrder.Prim Γ a) :
    model t = HigherOrder.compile t :=
  RelSquare.ext (fun _ => rfl) (fun _ => chosen_eq _)

theorem selected_contains {Γ a} (t : Term HigherOrder.Prim Γ a)
    {box : (STLCRelations.encoding representation (context Γ)).R}
    {ρ : Val ℚ (context Γ)}
    (h : (STLCRelations.encoding representation (context Γ)).Rel box ρ) :
    (STLCRelations.encoding representation a).Rel ((selected t).value box)
      (eval HigherOrder.meaning t ρ) := by
  have hp := preserves (selected t) h
  rw [selected_recover, model_eq_original] at hp
  exact hp

abbrev functionRep := exponential representation representation

/-- Close any compiled function using the original theorem for all source
terms. No program-specific extraction or enclosure theorem is needed. -/
def closed {a b} (t : Term HigherOrder.Prim [] (.arr a b)) :
    Top (STLCRelations.object representation a) (STLCRelations.object representation b) :=
  ofMaps ((HigherOrder.compile t).impl ())
    (Erased.mk (chosen (eval HigherOrder.meaning t ())))
    (by
      intro r s h
      simpa using HigherOrder.compile_contains t (box := ()) (ρ := ()) True.intro h)

def twice : Top functionRep functionRep := closed HigherOrder.iterateTwice

def capturedTwice := horizontal twice (selected HigherOrder.capturedLambda)

def runSelected (C I : Interval) : Interval := capturedTwice.value ((), C) I

def runDirect (C I : Interval) : Interval :=
  ((HigherOrder.compile HigherOrder.iterateTwice).impl ())
    (((HigherOrder.compile HigherOrder.capturedLambda).impl ((), C))) I

theorem selected_eq_direct : runSelected = runDirect := rfl

theorem capturedTwice_contains {C I : Interval} {c x : ℚ}
    (hc : Contains C c) (hx : Contains I x) :
    Contains (runSelected C I) ((x * x + c) * (x * x + c) + c) := by
  have hp := preserves capturedTwice (r := ((), C)) (s := ((), c)) ⟨True.intro, hc⟩ hx
  simpa [runSelected, capturedTwice, horizontal, twice, closed, selected, ofMaps, Realization.recover,
    Relational.compose,
    HigherOrder.capturedLambda, HigherOrder.iterateTwice, eval, lookup, HigherOrder.meaning] using hp

def indexedCaptured : Indexed (model HigherOrder.capturedLambda) :=
  ⟨(HigherOrder.compile HigherOrder.capturedLambda).impl, rfl⟩

noncomputable def twiceModel : RelSquare functionRep functionRep := twice.recover

def indexedTwice : Indexed twiceModel :=
  ⟨(HigherOrder.compile HigherOrder.iterateTwice).impl (),
    by simp [twiceModel, twice, closed, ofMaps, Realization.recover]⟩
def indexedComposite := Indexed.horizontal indexedTwice indexedCaptured
def runIndexed (C I : Interval) : Interval := indexedComposite.value ((), C) I

theorem indexed_eq_selected : runIndexed = runSelected := rfl

theorem indexed_full_recovery : indexedComposite.toTop = capturedTwice := by
  apply Realization.ext
  · simp [indexedComposite, Indexed.horizontal, Indexed.toTop, capturedTwice,
      horizontal, twice, twiceModel, closed, indexedTwice, indexedCaptured, model,
      selected, ofMaps, Realization.recover]
  · rfl

/-- The same box admits distinct semantic arguments. -/
theorem input_not_determined :
    Contains unitBox 0 ∧ Contains unitBox 1 ∧ (0 : ℚ) ≠ 1 := by
  norm_num [Contains, unitBox]

/-- Distinct representations also admit the same point. -/
theorem relation_not_injective :
    Contains unitBox 0 ∧ Contains (singleton 0) 0 ∧ unitBox ≠ singleton 0 := by
  refine ⟨by norm_num [Contains, unitBox], singleton_contains 0, ?_⟩
  intro h
  have := congrArg Interval.lo h
  norm_num [unitBox, singleton] at this

/-- Selecting one contained point cannot replace the original quantified relation. -/
theorem no_exact_decoder : ¬ ∃ decode : Interval → ℚ,
    ∀ I x, Contains I x → decode I = x := by
  rintro ⟨decode, h⟩
  have hz := h unitBox 0 input_not_determined.1
  have ho := h unitBox 1 input_not_determined.2.1
  exact input_not_determined.2.2 (hz.symm.trans ho)

def zeroWitness : (witness representation).R :=
  ⟨(unitBox, 0), input_not_determined.1⟩
def oneWitness : (witness representation).R :=
  ⟨(unitBox, 1), input_not_determined.2.1⟩

theorem witness_semantics_are_data :
    zeroWitness.val.1 = oneWitness.val.1 ∧ zeroWitness.val.2 ≠ oneWitness.val.2 :=
  ⟨rfl, input_not_determined.2.2⟩

/-- Even a noncomputable function of the erased observation cannot recover every
selected witness: these two witnesses have equal observations. -/
theorem no_full_witness_recovery : ¬ ∃ restore : Interval → (witness representation).R,
    ∀ w, restore w.val.1 = w := by
  rintro ⟨restore, h⟩
  have he : zeroWitness = oneWitness := (h zeroWitness).symm.trans (h oneWitness)
  exact witness_semantics_are_data.2 (congrArg (fun w => w.val.2) he)

def erasedZero : Realization (fun w : (witness representation).R => w.val.1) :=
  retainWitness zeroWitness

theorem erased_witness_recovery : erasedZero.recover = zeroWitness := Erased.out_mk _

/-- Two successive relational representation changes, each allowing many outputs.
The middle horizontal maps agree extensionally, despite different definitions. -/
def increment : Top representation representation :=
  ofMaps HigherOrder.increment (Erased.mk (fun x : ℚ => chosen (x + 1)))
    (by intro I x h; simpa using HigherOrder.increment_represents h)

abbrev upper : RelRep := ⟨ℚ, ℚ, (· ≤ ·)⟩
abbrev leQ : ℚ → ℚ → Prop := (· ≤ ·)

noncomputable def lower (n : ℚ) : RelSquare upper upper where
  impl x := chosen (x + n)
  spec x := chosen (x + (n + 1))
  preserves := by intro x y h; simp only [chosen_eq]; dsimp at h ⊢; linarith

def pastedOnce := vertical leQ leQ increment (Erased.mk (lower 1))
  (by intro x; simp [increment, ofMaps, Realization.recover, lower])

def pastedTwice := vertical leQ leQ pastedOnce (Erased.mk (lower 2))
  (by intro x; norm_num [pastedOnce, vertical, existentialSquare, Realization.recover, lower])

def runPasted (I : Interval) : Interval := pastedTwice.value I
theorem pasted_value : runPasted = HigherOrder.increment := rfl

theorem pasted_preserves {I : Interval} {z : ℚ}
    (h : CompRel (CompRel Contains (· ≤ ·)) (· ≤ ·) I z) :
    CompRel (CompRel Contains (· ≤ ·)) (· ≤ ·) (runPasted I) (z + 3) := by
  have hp := preserves pastedTwice h
  convert hp using 1 <;>
    norm_num [runPasted, pastedTwice, pastedOnce, vertical, existentialSquare, lower,
      Realization.recover]

theorem two_changes_reassociate :
    transportRelations pastedTwice.recover
      (CompRel Contains (CompRel (· ≤ ·) (· ≤ ·)))
      (CompRel Contains (CompRel (· ≤ ·) (· ≤ ·)))
      (compRel_assoc Contains (· ≤ ·) (· ≤ ·))
      (compRel_assoc Contains (· ≤ ·) (· ≤ ·)) =
    (vertical (CompRel leQ leQ) (CompRel leQ leQ) increment
      (Erased.mk (existentialSquare (lower 1) (lower 2)
        (by intro x; norm_num [lower])))
      (by intro x; simp [increment, ofMaps, Realization.recover, existentialSquare, lower])).recover := by
  have h := vertical_assoc leQ leQ leQ leQ increment
    (Erased.mk (lower 1)) (Erased.mk (lower 2))
    (by intro x; simp [increment, ofMaps, Realization.recover, lower])
    (by intro x; norm_num [lower])
  simpa only [pastedTwice, pastedOnce, vertical, Realization.recover, Erased.out_mk] using h

theorem wrong_middle_rejected :
    ¬ ∀ x, increment.recover.spec x = (lower 2).impl x := by
  intro h
  have := h 0
  norm_num [increment, ofMaps, Realization.recover, lower] at this

def indexedIncrement : Indexed increment.recover :=
  ⟨HigherOrder.increment, by simp [increment, ofMaps, Realization.recover]⟩
def indexedPasted := Indexed.vertical leQ leQ (lower 1)
  (by intro x; simp [increment, ofMaps, Realization.recover, lower]) indexedIncrement
def runIndexedPasted (I : Interval) : Interval := indexedPasted.value I
theorem indexed_vertical_agrees : runIndexedPasted = pastedOnce.value := rfl

def runWitnessObservation : Interval :=
  (mapWitness (horizontal increment increment) erasedZero).value

theorem selected_witness_semantic :
    (mapWitness (horizontal increment increment) erasedZero).recover.val.2 = 2 := by
  norm_num [mapWitness, horizontal, erasedZero, retainWitness, Realization.recover,
    witnessSquare, Relational.compose, increment, ofMaps, zeroWitness]

/-- A full witness can execute when both supplied components and both demanded
maps execute. The semantic point remains an explicit runtime argument. -/
def fullWitnessNeg (w : (witness representation).R) : (witness representation).R :=
  (witnessSquare negSquare).impl w

def constantZero : Top representation representation :=
  ofMaps (fun _ => unitBox) (Erased.mk (fun _ => 0))
    (by intro _ _ _; simpa using input_not_determined.1)
def constantOne : Top representation representation :=
  ofMaps (fun _ => unitBox) (Erased.mk (fun _ => 1))
    (by intro _ _ _; simpa using input_not_determined.2.1)

theorem observation_is_not_whole_model :
    constantZero.value = constantOne.value ∧ constantZero.recover ≠ constantOne.recover := by
  refine ⟨rfl, ?_⟩
  intro h
  have he := congrArg (fun f : RelSquare representation representation => f.spec 0) h
  norm_num [constantZero, constantOne, ofMaps, Realization.recover] at he

example : runSelected ⟨1, 2⟩ ⟨-1, 2⟩ = ⟨-5, 38⟩ := by
  change add (mul (add (mul ⟨-1, 2⟩ ⟨-1, 2⟩) ⟨1, 2⟩)
    (add (mul ⟨-1, 2⟩ ⟨-1, 2⟩) ⟨1, 2⟩)) ⟨1, 2⟩ = _
  norm_num [add, mul]

#guard runSelected ⟨1, 2⟩ ⟨-1, 2⟩ == ⟨-5, 38⟩
#guard runIndexed ⟨1, 2⟩ ⟨-1, 2⟩ == ⟨-5, 38⟩
#guard runDirect ⟨1, 2⟩ ⟨-1, 2⟩ == ⟨-5, 38⟩
#guard runPasted ⟨-1, 2⟩ == ⟨0, 3⟩
#guard runIndexedPasted ⟨-1, 2⟩ == ⟨0, 3⟩
#guard runWitnessObservation == ⟨1, 3⟩
#guard (fullWitnessNeg zeroWitness).val.2 == 0
#guard (fullWitnessNeg oneWitness).val.2 == -1

end IntervalAnalysis.RealizationExamples
