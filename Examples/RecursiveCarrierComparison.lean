import SquareKit.RecursiveCarrierComparison
import Examples.ExecutableHigherOrder

/-! Existing captured clients through the recursive primitive bridge, with
off-image and semantic-inspection controls. Source programs are reused. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Examples.RecursiveCarrierComparison
open CategoricalCompiler Squares SquareKit
open ExecutableRealization RecursiveCarrierComparison
open ExecutableHigherOrder (base meaning originalPrimitives)

/-- The old operations are unchanged. Only runtime realization evidence is new. -/
def arithmeticBridge : PrimitiveBridge originalPrimitives
  | _, _, .lit n => ⟨fun _ => (n, false), rfl⟩
  | _, _, .add => ⟨fun p => (p.1.1 + p.2.1, !p.1.2), rfl⟩
  | _, _, .mul => ⟨fun p => (p.1.1 * p.2.1, p.2.2), rfl⟩

def primitives := bridgePrimitives originalPrimitives arithmeticBridge

def captured (n : Nat) (tag : Bool) : ExecutableFunction.Function base base :=
  (ExecutableSquareCompiler.compileRealization base primitives lambdaExample).value ((), (n, tag))

def runCaptured (n x : Nat) : Nat × Bool := (captured n false).impl (x, true)

def runTwice (n x : Nat) : Nat :=
  ((((ExecutableSquareCompiler.compileRealization base primitives
    ExecutableHigherOrder.twice).value ()).impl (captured n false)).impl (x, true)).1

def runCase (left : Bool) : Nat :=
  ((ExecutableSquareCompiler.compileRealization base primitives capturedCase).value
    (((), (7, true)), if left then Sum.inl (3, false) else Sum.inr (3, true))).1

def runLet : Nat :=
  ((ExecutableSquareCompiler.compileRealization base primitives letExample).value ((), (7, false))).1

theorem arithmetic_relational : RelationalPrimitives originalPrimitives primitives := by
  intro a b p x y h
  cases p with
  | lit n => rfl
  | add => exact congrArg₂ Nat.add h.1 h.2
  | mul => exact congrArg₂ Nat.mul h.1 h.2

/-- The weaker route also covers nested functions and captured function inputs.
It supplies no equality of those represented function objects. -/
theorem twice_related :
    Related base (.arr (.arr .base .base) (.arr .base .base))
      ((compile (SquareCompiler.target base originalPrimitives) ExecutableHigherOrder.twice).impl ())
      ((ExecutableSquareCompiler.compileRealization base primitives ExecutableHigherOrder.twice).value ()) :=
  compile_related originalPrimitives primitives arithmetic_relational _ True.intro

/-- Full function recovery, not only equality of applications. -/
theorem captured_full (n : Nat) (tag : Bool) :
    captured n tag = forward base (.arr .base .base)
      ((compile (SquareCompiler.target base originalPrimitives) lambdaExample).impl ((), (n, tag))) :=
  compile_forward originalPrimitives arithmeticBridge lambdaExample ((), (n, tag))

theorem captured_correct (n x : Nat) (tag inputTag : Bool) :
    base.decode ((captured n tag).impl (x, inputTag)) = n + x := by
  have h := ExecutableSquareCompiler.compile_apply_commutes base primitives lambdaExample
    ((), (n, tag)) (x, inputTag)
  simpa [captured, lambdaExample, eval, lookup, meaning, ExecutableHigherOrder.chosen_eq,
    ExecutableSquareCompiler.encoding, base] using h

example (n : Nat) (tag : Bool) :
    backward base (.arr .base .base) (captured n tag) =
      (compile (SquareCompiler.target base originalPrimitives) lambdaExample).impl ((), (n, tag)) := by
  rw [captured_full, backward_forward]

example (n : Nat) (tag : Bool) :
    Related base (.arr .base .base)
      ((compile (SquareCompiler.target base originalPrimitives) lambdaExample).impl ((), (n, tag)))
      (captured n tag) := by
  rw [captured_full]
  exact observed_related_base_arrow (observed_forward _ _ _)

theorem substituted_capture (n : Nat) :
    (New.encoding base (.arr .base .base)).decode
      ((ExecutableSquareCompiler.compileRealization base primitives
        (lambdaExample.subst (Term.single (.prim (.lit n) .unit)))).value ()) =
      (Old.encoding base (.arr .base .base)).decode
        ((compile (SquareCompiler.target base originalPrimitives) lambdaExample).impl
          ((), (n, false))) := by
  apply compile_subst originalPrimitives arithmeticBridge lambdaExample
    (Term.single (.prim (.lit n) .unit)) ((), (n, false)) ()
  intro a v
  cases v with
  | here => simp [Term.single, eval, meaning, ExecutableHigherOrder.chosen_eq, lookup,
      Old.encoding, SquareCompiler.encoding, base]
  | there v => cases v

example : Observed base .base (7, false) (7, true) := rfl
example : forward base .base (7, false) ≠ (7, true) := by
  change (7, false) ≠ ((7 : Nat), true)
  decide

/-- An existing higher-order operation, enriched evaluation, used as a primitive. -/
inductive ApplyPrim : Ty → Ty → Type where
  | apply : ApplyPrim (.prod (.arr .base .base) .base) .base

def applyMeaning : {a b : Ty} → ApplyPrim a b → Val Nat a → Val Nat b
  | _, _, .apply => fun p => p.1 p.2

def oldApply : SquareCompiler.PrimitiveImpl base ApplyPrim applyMeaning where
  impl := fun p => match p with
    | .apply => (Squares.evaluation base base).impl
  correct := fun p x => by cases p; exact x.1.property x.2

def applyBridge : PrimitiveBridge oldApply
  | _, _, .apply => ⟨fun p => p.1.impl p.2, rfl⟩

def runPrimitive (n x : Nat) : Nat × Bool :=
  (bridgePrimitives oldApply applyBridge).impl .apply (captured n false, (x, true))

theorem primitive_correct (n x : Nat) : (runPrimitive n x).1 = n + x := by
  exact captured_correct n x false true

/-- Products and sums may contain arbitrarily nested arrows. -/
example (x : (Old.encoding base
    (.sum (.prod (.arr (.arr .base .base) (.arr .base .base)) .unit) .base)).R) :
    backward base _ (forward base _ x) = x := backward_forward _ _ _

/-- A noncomputable decoder is still admissible for the same source. -/
noncomputable def oldChosen : SquareCompiler.PrimitiveImpl
    ExecutableHigherOrder.chosenBase Arithmetic meaning where
  impl := fun p => match p with
       | .lit n => fun _ => (n, false)
       | .add => fun p => (p.1.1 + p.2.1, !p.1.2)
       | .mul => fun p => (p.1.1 * p.2.1, p.2.2)
  correct := by
         intro a b p x
         cases p <;> simp [SquareCompiler.objectInterp, SquareCompiler.encoding,
           SquareCompiler.Encoding.asRep, ExecutableHigherOrder.chosenBase, meaning,
           ExecutableHigherOrder.chosen_eq]

def chosenBridge : PrimitiveBridge oldChosen
  | _, _, .lit n => ⟨fun _ => (n, false), rfl⟩
  | _, _, .add => ⟨fun p => (p.1.1 + p.2.1, !p.1.2), rfl⟩
  | _, _, .mul => ⟨fun p => (p.1.1 * p.2.1, p.2.2), rfl⟩

def runChosenDecoder (n x : Nat) : Nat :=
  (((ExecutableSquareCompiler.compileRealization ExecutableHigherOrder.chosenBase
    (bridgePrimitives oldChosen chosenBridge) lambdaExample).value
      ((), (n, false))).impl (x, true)).1

namespace OffImage
/-- Neither surjectivity nor injectivity is imposed: all runtime naturals
decode to zero; the Boolean remains available as operational data. -/
abbrev base : Rep := ⟨Nat × Bool, Nat, fun _ => 0⟩

def oldZero : FunctionRep base base :=
  ⟨(fun _ => (0, false), fun _ => 0), fun _ => rfl⟩
def oldIdentity : FunctionRep base base :=
  ⟨(fun _ => (0, false), id), fun _ => rfl⟩
def newZero : ExecutableFunction.Function base base :=
  ⟨fun _ => (0, false), Erased.mk (fun _ => 0), fun _ => by simp [base]⟩
def newIdentity : ExecutableFunction.Function base base :=
  ⟨fun _ => (0, false), Erased.mk id, fun _ => by simp [base]⟩

theorem same_runtime : newZero.impl = newIdentity.impl := rfl

theorem distinct_semantics : newZero.spec.out 1 ≠ newIdentity.spec.out 1 := by
  simp [newZero, newIdentity, Erased.out_mk]

theorem related_but_not_observed :
    Related base (.arr .base .base) oldZero newIdentity ∧
      ¬ Observed base (.arr .base .base) oldZero newIdentity := by
  constructor
  · intro x y h; rfl
  · intro h
    have h' := congrFun h 1
    simp [oldZero, newIdentity, Old.encoding, New.encoding, SquareCompiler.encoding,
      ExecutableSquareCompiler.encoding, Erased.out_mk] at h'

theorem full_conversion_preserves_off_image :
    (forward base (.arr .base .base) oldIdentity).spec.out (1 : Nat) = (1 : Nat) := by
  rw [forward_spec]; rfl

theorem full_roundtrip : backward base (.arr .base .base)
    (forward base (.arr .base .base) oldIdentity) = oldIdentity :=
  backward_forward _ _ _

/-- The old language can inspect the stored semantic function. Its decoder
contract is satisfied because the result decoder forgets the inspected value. -/
inductive Inspect : Ty → Ty → Type where
  | inspect : Inspect (.arr .base .base) .base

def inspectMeaning : {a b : Ty} → Inspect a b → Val Nat a → Val Nat b
  | _, _, .inspect => fun _ => 0

def inspector : SquareCompiler.PrimitiveImpl base Inspect inspectMeaning where
  impl := fun p => match p with
    | .inspect => fun f => (f.val.2 (1 : Nat), false)
  correct := fun p _ => by cases p; rfl

/-- Even a mathematically arbitrary function of the executable runtime edge
cannot realize this old primitive for every selected semantic witness. -/
theorem no_runtime_only_inspector :
    ¬ ∃ k : (base.R → base.R) → base.R,
      ∀ f : (New.encoding base (.arr .base .base)).R,
        k f.impl = (transport (SquareCompiler.primitiveSquare inspector .inspect)).impl f := by
  rintro ⟨k, hk⟩
  have h0 := hk newZero
  have h1 := hk newIdentity
  change k newZero.impl = (newZero.spec.out 1, false) at h0
  change k newIdentity.impl = (newIdentity.spec.out 1, false) at h1
  simp only [newZero, newIdentity, Erased.out_mk, id_eq] at h0 h1
  have h : (0, false) = ((1 : Nat), false) := h0.symm.trans h1
  exact Nat.zero_ne_one (congrArg Prod.fst h)

/-- A weaker semantic bridge can discard the inspected runtime value. This
satisfies the old decoder contract but fails exact selected-witness recovery. -/
def weakInspector : ExecutableSquareCompiler.Primitives base Inspect inspectMeaning where
  impl := fun p => match p with | .inspect => fun _ => (0, false)
  correct := fun p _ => by cases p; rfl

theorem weak_not_exact :
    weakInspector.impl .inspect newIdentity ≠
      (transport (SquareCompiler.primitiveSquare inspector .inspect)).impl newIdentity := by
  intro h
  have h' := congrArg Prod.fst h
  change 0 = newIdentity.spec.out 1 at h'
  simp only [newIdentity, Erased.out_mk, id_eq] at h'
  exact Nat.zero_ne_one h'

end OffImage

namespace HigherOrderControl
abbrev base : Rep := ⟨Bool, Nat, fun b => if b then 2 else 0⟩

def oldZero : FunctionRep base base :=
  ⟨(fun _ => false, fun _ => 0), fun _ => rfl⟩

def newOther : ExecutableFunction.Function base base :=
  ⟨fun _ => false, Erased.mk (fun n => if n = 1 then 2 else 0), by
    intro x; cases x <;> simp [base, Erased.out_mk]⟩

/-- This well-formed old function observes the semantic input at 1, which
the base decoder never produces. Its result is observable at base type. -/
def inspector : FunctionRep (Squares.exponential base base) base :=
  ⟨(fun f => decide (f.val.2 1 = 2), fun f => if f 1 = 2 then 2 else 0), by
    intro f
    change (if decide (f.val.2 1 = 2) then 2 else 0) = if f.val.2 1 = 2 then 2 else 0
    by_cases h : f.val.2 1 = 2 <;> simp [h]⟩

/-- Exact transport of an arbitrary higher-order function need not preserve
the application-only relation on its inputs. Thus relational admission cannot
be inferred from the existence of the logical carrier equivalence. -/
theorem exact_not_relational :
    ¬ Related base (.arr (.arr .base .base) .base) inspector
      (forward base (.arr (.arr .base .base) .base) inspector) := by
  intro h
  have inputs : Related base (.arr .base .base) oldZero newOther := fun _ _ _ => rfl
  have result := h oldZero newOther inputs
  change (if decide (oldZero.val.2 1 = 2) then (2 : Nat) else 0) =
    if decide (newOther.spec.out 1 = 2) then 2 else 0 at result
  simp [oldZero, newOther, Erased.out_mk] at result

end HigherOrderControl

/-- Retain the existing incompatible-function control under its original decoder. -/
example (f : ExecutableFunction.Function Squares.forgetBool ExecutableHigherOrder.exactBool)
    (h : ∀ b, f.impl b = b) : False :=
  ExecutableHigherOrder.incompatible_identity f h

#guard runCaptured 7 5 == (12, true)
#guard runTwice 7 5 == 19
#guard runPrimitive 7 5 == (12, true)
#guard runChosenDecoder 7 5 == 12
#guard runCase true == 10
#guard runCase false == 21
#guard runLet == 98

end Examples.RecursiveCarrierComparison
