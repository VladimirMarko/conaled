import Examples.ObservationFrontend.Providers
import Examples.SelectedObservation
import Examples.RelationalRealization
import Examples.RecursiveCarrierComparison

namespace Examples.ObservationFrontend

noncomputable def chosen : Nat := Classical.choice (show Nonempty Nat from ⟨7⟩)

observation direct : Nat := (3, chosen).1

example : direct = 3 := rfl
example : direct = direct.source := direct.correct
#guard direct == 3

open Providers
open Squares
open SquareKit.ExecutableRealization.Examples

observation namedProjection : Nat → Nat := fun n => first (pair n)
observation nested : Nat → Nat := fun n => ((Providers.chosen n, pair n), Providers.chosen n).1.2.1
observation localBinding : Nat → Nat := fun n =>
  let p := pair n
  let next := p.1 + 4
  (next, p.2).1
observation composed : Nat → Nat := twice named
observation captured : Nat → Nat → Nat := fun n =>
  let p := pair n
  fun x => p.1 + x
observation dependentValue : Nat → Nat := fun n => (dependent n).payload.val
observation repaired : Nat → Nat := fun n => (sealed n).1
observation secondWithPrimitive : Nat → Nat := fun n => (pair n).2

observation horizontal : Nat → Nat :=
  (Squares.compose incrementModel incrementModel).impl
observation vertical : Nat → Nat :=
  (Squares.vertical (fun n => n * 3) (fun n => n * 3) upperModel lowerModel
    (by intro n; simp [upperModel, lowerModel, middleAgain, chosenAdd_eq, Nat.add_assoc])).impl

-- The original #792 construction, now expressed with ordinary products.
noncomputable def oraclePair (n : Nat) : Nat × Nat :=
  (n + 1, OracleComputation.haltingAnswer n)
observation oracleFirst : Nat → Nat := fun n => (oraclePair n).1

theorem oracle_first_code (n : Nat) :
    Examples.SelectedObservation.firstCode.eval n = Part.some (oracleFirst n) := by
  exact Examples.SelectedObservation.first_code_meaning OracleComputation.haltingAnswer n

theorem oracle_second_no_ordinary (q : Nat.Partrec.Code) :
    ¬ ∀ n, q.eval n = Part.some (oraclePair n).2 :=
  Examples.SelectedObservation.second_no_ordinary q

abbrev Record := Int × String
def key (r : Record) := r.1
observation sortThenHead : List Record → Option Record := fun xs =>
  (Squares.compose (Applications.Sorting.Head.headModel (id : Record → Record))
    (Applications.Sorting.Head.sortingModel key id)).spec xs
observation retainedSort : List Record → List Record :=
  (Applications.Sorting.Head.sortingModel key id).impl

example (xs : List Record) :
    Applications.Sorting.Head.FirstMaximum key xs (sortThenHead xs) := by
  change Applications.Sorting.Head.FirstMaximum key xs
    (Applications.Sorting.Head.select key id xs)
  exact Applications.Sorting.Head.select_representation_spec key id xs

example : sortThenHead [(2, "low"), (5, "first"), (5, "second")] = some (5, "first") := rfl

observation relational : IntervalAnalysis.Interval → IntervalAnalysis.Interval :=
  (IntervalAnalysis.RealizationExamples.model IntervalAnalysis.HigherOrder.capturedLambda).impl
    ((), IntervalAnalysis.unitBox)

theorem no_relational_witness_recovery :
    ¬ ∃ restore : IntervalAnalysis.Interval → (Relational.witness IntervalAnalysis.representation).R,
      ∀ w, restore w.val.1 = w :=
  IntervalAnalysis.RealizationExamples.no_full_witness_recovery

observation recursiveCaptured : Nat → Nat → Nat × Bool := fun n x =>
  (Examples.RecursiveCarrierComparison.captured n false).impl (x, true)

observation realizedComposition : Nat → Nat :=
  (Squares.compose increment.recover increment.recover).impl

-- A richer input representation makes the previously absent observation data
-- available. This does not recover semantics from the erased runtime edge.
observation richInspection :
    Squares.FunctionRep Examples.RecursiveCarrierComparison.OffImage.base
      Examples.RecursiveCarrierComparison.OffImage.base → Nat :=
  fun f => f.val.2 1

namespace Extension
open Examples.ObservationExtension

observation contents : FIFO.State → List Nat := FIFO.contents
observation reveal : FIFO.State → Sum Unit Unit := FIFO.reveal
observation rotated : FIFO.State → Option Nat := FIFO.rotated [.delete]

theorem same_old_observation : contents FIFO.leftState = contents FIFO.rightState := rfl
theorem stronger_distinguishes : reveal FIFO.leftState ≠ reveal FIFO.rightState :=
  FIFO.reveal_different
theorem no_old_quotient_recovery :
    ¬ ∃ f : Quotient FIFO.old → Sum Unit Unit,
      ∀ q, f (Quotient.mk FIFO.old q) = reveal q := FIFO.reveal_no_factor

theorem compatible_extension (x y : FIFO.State) :
    (SquareKit.ObservationExtension.extend FIFO.old rotated).r x y ↔ FIFO.old.r x y :=
  FIFO.admitted [.delete] x y

theorem selected_bridge :
    rotated FIFO.leftState = Examples.SelectedObservation.ExistingClient.fifo.value :=
  FIFO.rotated_value

end Extension

theorem no_runtime_only_inspector :
    ¬ ∃ k : (Examples.RecursiveCarrierComparison.OffImage.base.R →
        Examples.RecursiveCarrierComparison.OffImage.base.R) →
          Examples.RecursiveCarrierComparison.OffImage.base.R,
      ∀ f : (SquareKit.RecursiveCarrierComparison.New.encoding
        Examples.RecursiveCarrierComparison.OffImage.base (.arr .base .base)).R,
        k f.impl = (SquareKit.RecursiveCarrierComparison.transport
          (SquareCompiler.primitiveSquare
            Examples.RecursiveCarrierComparison.OffImage.inspector .inspect)).impl f :=
  Examples.RecursiveCarrierComparison.OffImage.no_runtime_only_inspector

-- These distinguish exact decoded semantics from recursive application-only
-- evidence. Frontend lowering does not change their quantified contracts.
example : ¬ SquareKit.RecursiveCarrierComparison.Related
    Examples.RecursiveCarrierComparison.HigherOrderControl.base
    (.arr (.arr .base .base) .base)
    Examples.RecursiveCarrierComparison.HigherOrderControl.inspector
    (SquareKit.RecursiveCarrierComparison.forward _ _
      Examples.RecursiveCarrierComparison.HigherOrderControl.inspector) :=
  Examples.RecursiveCarrierComparison.HigherOrderControl.exact_not_relational

#guard namedProjection 7 == 8
#guard nested 7 == 8
#guard localBinding 7 == 12
#guard composed 7 == 9
#guard captured 7 5 == 13
#guard dependentValue 7 == 0
#guard repaired 7 == 8
#guard secondWithPrimitive 7 == 9
#guard horizontal 7 == 9
#guard vertical 7 == 8
#guard oracleFirst 7 == 8
#guard recursiveCaptured 7 5 == (12, true)
#guard realizedComposition 7 == 9
#guard richInspection Examples.RecursiveCarrierComparison.OffImage.oldZero == 0
#guard richInspection Examples.RecursiveCarrierComparison.OffImage.oldIdentity == 1
#guard Extension.rotated Examples.ObservationExtension.FIFO.leftState == some 3

end Examples.ObservationFrontend
