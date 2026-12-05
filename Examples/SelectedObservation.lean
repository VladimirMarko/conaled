import Applications.OracleComputation.SelectedObservation
import Examples.ObservationExtension
import Examples.IdealizedTargets

/-! Checked observations in ordinary and halting-oracle settings, with explicit
information-loss, partiality and captured-dependency controls. -/
namespace Examples.SelectedObservation
open _root_.OracleComputation _root_.OracleComputation.SelectedObservation
open SquareKit
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def input : Scalar Unit := .leaf ()

/-- One construction is interpreted in both settings without changing its syntax. -/
def construction : Source Unit (.prod .nat .nat) :=
  .pair (.scalar (Scalar.succ input)) (.scalar (Scalar.query input))
def first : Source Unit .nat := .fst construction
def second : Source Unit .nat := .snd construction

theorem first_meaning (oracle : Nat → Nat) (n : Nat) :
    Source.denote oracle (fun _ => n) first = (n + 1, oracle n).1 := rfl

theorem transparent_first : Source.denote haltingAnswer (fun _ => 2) first = 3 := rfl

theorem first_needs_nothing : Source.needsQuery first = false := rfl
theorem second_needs_query : Source.needsQuery second = true := rfl

def firstCode : Nat.Partrec.Code :=
  Scalar.ordinary .zero (fun _ : Unit => Source.inputCode) (Source.normalize first)

theorem first_admitted : Source.lower none first = some firstCode := rfl

theorem first_code_meaning (oracle : Nat → Nat) (n : Nat) :
    firstCode.eval n = Part.some (Source.denote oracle (fun _ => n) first) := by
  obtain ⟨q, hq, hv⟩ := Source.lower_without_query oracle first first_needs_nothing
  rw [first_admitted] at hq
  cases Option.some.inj hq
  exact hv n

theorem first_eventually_observed (n : Nat) : ∃ bound, observe bound firstCode n = some (n + 1) := by
  apply (observe_complete firstCode n (n + 1)).mp
  rw [first_code_meaning (fun _ => 0)]
  exact Part.mem_some _

/-- The bound is an evaluator bound, not a runtime cost or fuel-free decider. -/
theorem early_unknown_but_total : observe 0 firstCode 2 = none ∧ (firstCode.eval 2).Dom := by
  constructor
  · simp [observe, Nat.Partrec.Code.evaln]
  · rw [first_code_meaning (fun _ => 0)]
    trivial

/-- Named abstraction and substitution insert an increment before the same construction. -/
def increment (_ : Unit) : Scalar Unit := Scalar.succ input
def composed : Source Unit .nat := Source.bind increment first

theorem composed_meaning (oracle : Nat → Nat) (n : Nat) :
    Source.denote oracle (fun _ => n) composed = n + 2 := by
  rw [composed, Source.denote_bind]
  rfl

theorem substitution_exposes_query :
    Source.needsQuery (Source.bind (fun _ : Unit => Scalar.query input) first) = true := rfl

theorem missing_diagnosis : Source.lower none second = none :=
  (Source.lower_missing_iff second).mpr second_needs_query

/-- Ordinary code cannot implement the demanded halting observation for all inputs. -/
theorem second_no_ordinary (q : Nat.Partrec.Code) :
    ¬ ∀ n, q.eval n = Part.some (Source.denote haltingAnswer (fun _ => n) second) := by
  intro h
  exact Examples.OracleComputation.no_ordinary_halting_realizer q (funext h)

theorem second_relative (n : Nat) :
    eval haltingOracle (Scalar.code (fun _ : Unit => Source.inputCode) (Source.normalize second)) n =
      Part.some (haltingAnswer n) :=
  Scalar.code_correct haltingAnswer _ (fun _ n => n)
    (fun _ n => Source.inputCode_correct _ n) _ n

/-- The ordinary realization is supplied as code plus its law, not selected classically. -/
def effectivePrimitive : Scalar.OrdinaryPrimitive (fun n => n + 2) :=
  ⟨Examples.OracleComputation.plusTwo, Examples.OracleComputation.plusTwo_eval⟩

theorem same_construction_effective : ∃ c,
    Source.lower (some effectivePrimitive.implementation) second = some c ∧
      ∀ n, c.eval n = Part.some (n + 2) :=
  Source.lower_with_primitive _ effectivePrimitive second

/-- The same selected observation changes setting via the existing substitution theorem. -/
theorem relative_effective_comparison :
    eval (fun _ => Part.some 0)
      (substitute (.comp .succ .succ)
        (Scalar.code (fun _ : Unit => Source.inputCode) (Source.normalize second))) =
    eval (fun n => Part.some (n + 2))
      (Scalar.code (fun _ : Unit => Source.inputCode) (Source.normalize second)) := by
  apply Scalar.change_setting
  funext n
  simp [eval]

theorem composed_discharge (r q : Code) :
    substitute r (substitute q (Scalar.code (fun _ : Unit => Source.inputCode)
      (Source.normalize composed))) =
    substitute (substitute r q) (Scalar.code (fun _ : Unit => Source.inputCode)
      (Source.normalize composed)) := Scalar.discharge_comp _ _ _ _

/-- The inference is deliberately not minimal for a fixed primitive interpretation. -/
theorem syntactic_not_semantic_minimal : Source.needsQuery second = true ∧
    (∀ n, Source.denote (fun _ => 7) (fun _ => n) second = 7) := ⟨rfl, fun _ => rfl⟩

/-- Returning a function does not permit hiding a demanded oracle in its environment. -/
noncomputable def captured (n : Nat) : Nat × (Unit → Nat) :=
  (n + 1, fun _ => haltingAnswer n)

theorem captured_first (n : Nat) : (captured n).1 = n + 1 := rfl

def capturedFirst (n : Nat) : ExecutableRealization.Realization
    (fun p : Nat × (Unit → Nat) => p.1) :=
  retainObservation (fun p : Nat × (Unit → Nat) => p.1) (Erased.mk (captured n)) (n + 1)
    (by simp [captured])

theorem captured_apply_no_ordinary (q : Nat.Partrec.Code) :
    ¬ ∀ n, q.eval n = Part.some ((captured n).2 ()) := by
  intro h
  exact Examples.OracleComputation.no_ordinary_halting_realizer q (funext h)

/-- The index is type-only for the selected zero value, but data for the other observer. -/
noncomputable def dependent (n : Nat) : Σ k : Nat, Fin (k + 1) :=
  ⟨haltingAnswer n, ⟨0, Nat.zero_lt_succ _⟩⟩

theorem dependent_payload (n : Nat) : (dependent n).2.val = 0 := rfl

def dependentPayload (n : Nat) : ExecutableRealization.Realization
    (fun p : (Σ k : Nat, Fin (k + 1)) => p.2.val) :=
  retainObservation (fun p : (Σ k : Nat, Fin (k + 1)) => p.2.val)
    (Erased.mk (dependent n)) 0 (by rw [Erased.out_mk]; rfl)

theorem dependent_index_no_ordinary (q : Nat.Partrec.Code) :
    ¬ ∀ n, q.eval n = Part.some (dependent n).1 := by
  intro h
  exact Examples.OracleComputation.no_ordinary_halting_realizer q (funext h)

/-- Strict partial pairing cannot use the pure product-elimination law. -/
theorem strict_pair_not_total (oracle : Nat →. Nat) (n : Nat) :
    ¬ (eval oracle (.comp .left (.pair .succ Examples.OracleComputation.diverge)) n).Dom := by
  intro h
  exact Examples.OracleComputation.diverge_never oracle n h.1.2

/-- Pointwise witnesses still do not supply a uniform executable capability. -/
theorem pointwise_not_uniform :
    (∀ n, ∃ q : Nat.Partrec.Code, ∀ m, q.eval m = Part.some (haltingAnswer n)) ∧
      ¬ ∃ select : Nat → Nat.Partrec.Code, Computable select ∧
        ∀ n, (select n).eval 0 = Part.some (haltingAnswer n) :=
  Examples.IdealizedTargets.extraction_separator

namespace ExistingClient
open Examples.ObservationExtension

/-- Native list execution realizes the existing FIFO observer for any supplied contents.
The arbitrary mathematical state remains erased, with its decoder equation supplied separately. -/
@[macro_inline] def fifoFromContents (cs : List (Sequences.AbstractFIFO.Command Nat))
    (q : Erased FIFO.State) (contents : List Nat) (hc : contents = FIFO.contents q.out) :
    ExecutableRealization.Realization (FIFO.rotated cs) :=
  retainObservation (FIFO.rotated cs) q
    (Sequences.AbstractFIFO.client (Sequences.AbstractFIFO.lists Nat) cs
      (Sequences.AbstractFIFO.Extension.rotate (Sequences.AbstractFIFO.lists Nat) contents))
    (by rw [hc]; exact (FIFO.rotated_square cs q.out).symm)

def fifo : ExecutableRealization.Realization (FIFO.rotated [.delete]) :=
  fifoFromContents [.delete] (Erased.mk FIFO.leftState) [1,2,3] (by rw [Erased.out_mk]; rfl)

theorem fifo_exact : fifo.value = FIFO.rotated [.delete] FIFO.leftState := by
  simpa only [fifo, fifoFromContents, retainObservation, Erased.out_mk] using fifo.correct

theorem fifo_respects_old (x y : FIFO.State) (h : FIFO.old.r x y) :
    FIFO.rotated [.delete] x = FIFO.rotated [.delete] y := FIFO.rotated_compatible _ h

theorem fifo_extension (x y : FIFO.State) :
    (ObservationExtension.extend FIFO.old (FIFO.rotated [.delete])).r x y ↔ FIFO.old.r x y :=
  ObservationExtension.extend_iff _ _ (FIFO.rotated_compatible _) x y

/-- An exact selected parser witness remains a Type-valued runtime observation. -/
def parser : ExecutableRealization.Realization Parsing.selected :=
  retainObservation Parsing.selected (Erased.mk Parsing.left) (Parsing.selected Parsing.left)
    (congrArg Parsing.selected (Erased.out_mk Parsing.left)).symm

theorem parser_exact : parser.value = Parsing.selected Parsing.left := by
  simp only [parser, retainObservation]

theorem parser_not_other : parser.value ≠ Parsing.selected Parsing.right := by
  rw [parser_exact]
  exact Parsing.selected_different

theorem recognition_cannot_supply_selected :
    ¬ ∃ f : Quotient Parsing.recognition → LanguageWitnesses.Decision (Parsing.P []),
      ∀ p, f (Quotient.mk Parsing.recognition p) = Parsing.selected p :=
  Parsing.selected_no_factor
end ExistingClient
end Examples.SelectedObservation
