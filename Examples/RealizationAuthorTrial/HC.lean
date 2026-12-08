import Examples.RecursiveCarrierComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace RealizationAuthorTrial.HC
open CategoricalCompiler Squares SquareKit
open RecursiveCarrierComparison
open ExecutableSquareCompiler (compileRealization)

abbrev unary : Ty := .arr .base .base
abbrev nested : Ty := .arr unary unary

/-- Capture n, then f, then return the closure x ↦ f (n + x). -/
def source : Term Arithmetic [.base] nested :=
  .lam (.lam (.app (.var (.there .here))
    (.prim .add (.pair (.var (.there (.there .here))) (.var .here)))))

section Arbitrary
variable {base : Rep.{0}}
variable {meaning : {a b : Ty} → Arithmetic a b → Val base.S a → Val base.S b}
variable (Q : SquareCompiler.PrimitiveImpl base Arithmetic meaning)
variable (bridge : PrimitiveBridge Q)

theorem source_preservation (ρ : (New.encoding base (context [.base])).R) :
    (New.encoding base nested).decode
      ((compileRealization base (bridgePrimitives Q bridge) source).value ρ) =
      eval meaning source ((New.encoding base (context [.base])).decode ρ) :=
  ExecutableSquareCompiler.compile_commutes base _ source ρ

theorem source_exact (ρ : (Old.encoding base (context [.base])).R) :
    (compileRealization base (bridgePrimitives Q bridge) source).value
      (forward base _ ρ) =
    forward base nested ((compile (SquareCompiler.target base Q) source).impl ρ) :=
  compile_forward Q bridge source ρ

theorem source_recovery (ρ : (New.encoding base (context [.base])).R) :
    backward base nested
      ((compileRealization base (bridgePrimitives Q bridge) source).value ρ) =
      (compile (SquareCompiler.target base Q) source).impl (backward base _ ρ) :=
  compile_backward Q bridge source ρ

theorem source_roundtrip (ρ : (New.encoding base (context [.base])).R) :
    forward base nested (backward base nested
      ((compileRealization base (bridgePrimitives Q bridge) source).value ρ)) =
      (compileRealization base (bridgePrimitives Q bridge) source).value ρ :=
  forward_backward _ _ _

/-- Equality on every semantic argument, including arguments outside decoder images. -/
theorem source_semantics (n : base.R) (f : base.S → base.S) (x : base.S) :
    ((compileRealization base (bridgePrimitives Q bridge) source).value ((), n)).spec.out f x =
      f (meaning Arithmetic.add (base.decode n, x)) := by
  have h := source_preservation Q bridge ((), n)
  exact congrFun (congrFun h f) x

theorem source_all_semantic_arguments
    (ρ : (Old.encoding base (context [.base])).R) (f : base.S → base.S) (x : base.S) :
    ((compileRealization base (bridgePrimitives Q bridge) source).value
      (forward base _ ρ)).spec.out f x =
      ((compile (SquareCompiler.target base Q) source).impl ρ).val.2 f x := by
  rw [source_exact, forward_spec]

end Arbitrary

namespace Tagged
open Examples.ExecutableHigherOrder (base chosenBase chosen_eq meaning)
open Examples.RecursiveCarrierComparison
  (arithmeticBridge oldChosen chosenBridge)

def plusTwo : ExecutableFunction.Function base base where
  impl := fun p => (p.1 + 2, p.2)
  spec := Erased.mk (fun n => n + 2)
  commutes := by intro p; simp [base]

def chosenPlusTwo : ExecutableFunction.Function chosenBase chosenBase where
  impl := fun p => (p.1 + 2, p.2)
  spec := Erased.mk (fun (n : Nat) => n + 2)
  commutes := by intro p; simp [chosenBase, chosen_eq]

def closure (n : Nat × Bool) :=
  (compileRealization base (bridgePrimitives
    Examples.ExecutableHigherOrder.originalPrimitives arithmeticBridge) source).value ((), n)

def chosenClosure (n : Nat × Bool) :=
  (compileRealization chosenBase (bridgePrimitives oldChosen chosenBridge) source).value ((), n)

def run (n x : Nat × Bool) : Nat × Bool := ((closure n).impl plusTwo).impl x
def runChosen (n x : Nat × Bool) : Nat × Bool :=
  ((chosenClosure n).impl chosenPlusTwo).impl x

theorem full_meaning (n : Nat × Bool) (f : Nat → Nat) (x : Nat) :
    (closure n).spec.out f x = f (n.1 + x) := by
  simpa [closure, meaning, chosen_eq, base] using
    source_semantics Examples.ExecutableHigherOrder.originalPrimitives arithmeticBridge n f x

theorem chosen_full_meaning (n : Nat × Bool) (f : Nat → Nat) (x : Nat) :
    (chosenClosure n).spec.out f x = f (n.1 + x) := by
  simpa [chosenClosure, meaning, chosen_eq, chosenBase] using
    source_semantics oldChosen chosenBridge n f x

theorem selected_tag (n x : Nat × Bool) : run n x = (n.1 + x.1 + 2, !n.2) := rfl
theorem chosen_selected_tag (n x : Nat × Bool) :
    runChosen n x = (n.1 + x.1 + 2, !n.2) := rfl

theorem chosen_exact (n : Nat × Bool) :
    chosenClosure n = forward chosenBase nested
      ((compile (SquareCompiler.target chosenBase oldChosen) source).impl ((), n)) :=
  source_exact oldChosen chosenBridge ((), n)

theorem chosen_recovery (n : Nat × Bool) :
    backward chosenBase nested (chosenClosure n) =
      (compile (SquareCompiler.target chosenBase oldChosen) source).impl ((), n) :=
  source_recovery oldChosen chosenBridge ((), n)

#guard run (3, false) (4, true) == (9, true)
#guard run (1, true) (2, false) == (5, false)
#guard runChosen (3, false) (4, true) == (9, true)
#guard runChosen (1, true) (2, false) == (5, false)
end Tagged

namespace Controls
open Examples.RecursiveCarrierComparison

theorem non_surjective :
    ¬ Function.Surjective OffImage.base.decode := by
  intro h
  obtain ⟨x, hx⟩ := h 1
  exact Nat.zero_ne_one hx

theorem non_surjective_nested_roundtrip
    (v : (Old.encoding OffImage.base nested).R) :
    backward OffImage.base nested (forward OffImage.base nested v) = v :=
  backward_forward _ _ _

theorem off_image_distinction :
    OffImage.newZero.spec.out 1 ≠ OffImage.newIdentity.spec.out 1 :=
  OffImage.distinct_semantics
theorem off_image_recovery :
    (forward OffImage.base unary OffImage.oldIdentity).spec.out (1 : Nat) = (1 : Nat) :=
  OffImage.full_conversion_preserves_off_image
theorem no_inspector :
    ¬ ∃ k : (OffImage.base.R → OffImage.base.R) → OffImage.base.R,
      ∀ f : (New.encoding OffImage.base unary).R,
        k f.impl =
          (transport (SquareCompiler.primitiveSquare OffImage.inspector .inspect)).impl f :=
  OffImage.no_runtime_only_inspector
theorem weak_inspector_not_exact :
    OffImage.weakInspector.impl .inspect OffImage.newIdentity ≠
      (transport (SquareCompiler.primitiveSquare OffImage.inspector .inspect)).impl
        OffImage.newIdentity := OffImage.weak_not_exact
theorem higher_order_admission :
    ¬ Related HigherOrderControl.base (.arr unary .base) HigherOrderControl.inspector
      (forward HigherOrderControl.base (.arr unary .base) HigherOrderControl.inspector) :=
  HigherOrderControl.exact_not_relational
theorem application_relation_not_full :
    Related OffImage.base unary OffImage.oldZero OffImage.newIdentity ∧
      ¬ Observed OffImage.base unary OffImage.oldZero OffImage.newIdentity :=
  OffImage.related_but_not_observed

theorem observation_not_selected_tag :
    Observed Examples.ExecutableHigherOrder.base .base (7, false) (7, true) ∧
      forward Examples.ExecutableHigherOrder.base .base (7, false) ≠ (7, true) :=
  ⟨rfl, by change (7, false) ≠ ((7 : Nat), true); decide⟩

end Controls

/-- Reuse the first source, bind its returned closure once, and share that
closure between the first projection and the twice-applying projection. -/
def pairSource : Term Arithmetic [unary, .base] (.prod unary unary) :=
  .letE (.app (source.rename (fun v => .there v)) (.var .here))
    (.pair (.var .here)
      (.lam (.app (.var (.there .here))
        (.app (.var (.there .here)) (.var .here)))))

section Reuse
variable {base : Rep.{0}}
variable {meaning : {a b : Ty} → Arithmetic a b → Val base.S a → Val base.S b}
variable (Q : SquareCompiler.PrimitiveImpl base Arithmetic meaning)
variable (bridge : PrimitiveBridge Q)

theorem pair_preservation (ρ : (New.encoding base (context [unary, .base])).R) :
    (New.encoding base (.prod unary unary)).decode
      ((compileRealization base (bridgePrimitives Q bridge) pairSource).value ρ) =
      eval meaning pairSource ((New.encoding base (context [unary, .base])).decode ρ) :=
  ExecutableSquareCompiler.compile_commutes base _ pairSource ρ

theorem pair_exact (ρ : (Old.encoding base (context [unary, .base])).R) :
    (compileRealization base (bridgePrimitives Q bridge) pairSource).value
      (forward base _ ρ) =
      forward base (.prod unary unary)
        ((compile (SquareCompiler.target base Q) pairSource).impl ρ) :=
  compile_forward Q bridge pairSource ρ

theorem pair_recovery (ρ : (New.encoding base (context [unary, .base])).R) :
    backward base (.prod unary unary)
      ((compileRealization base (bridgePrimitives Q bridge) pairSource).value ρ) =
      (compile (SquareCompiler.target base Q) pairSource).impl (backward base _ ρ) :=
  compile_backward Q bridge pairSource ρ

theorem pair_roundtrip (ρ : (New.encoding base (context [unary, .base])).R) :
    forward base (.prod unary unary) (backward base (.prod unary unary)
      ((compileRealization base (bridgePrimitives Q bridge) pairSource).value ρ)) =
      (compileRealization base (bridgePrimitives Q bridge) pairSource).value ρ :=
  forward_backward _ _ _

theorem pair_semantics (n : base.R) (f : ExecutableFunction.Function base base) :
    (New.encoding base (.prod unary unary)).decode
      ((compileRealization base (bridgePrimitives Q bridge) pairSource).value (((), n), f)) =
      (fun x => f.spec.out (meaning Arithmetic.add (base.decode n, x)),
       fun x => f.spec.out (meaning Arithmetic.add
         (base.decode n, f.spec.out (meaning Arithmetic.add (base.decode n, x))))) :=
  pair_preservation Q bridge (((), n), f)

theorem pair_all_semantic_arguments
    (ρ : (Old.encoding base (context [unary, .base])).R) :
    (New.encoding base (.prod unary unary)).decode
      ((compileRealization base (bridgePrimitives Q bridge) pairSource).value
        (forward base _ ρ)) =
      (Old.encoding base (.prod unary unary)).decode
        ((compile (SquareCompiler.target base Q) pairSource).impl ρ) := by
  rw [pair_exact, decode_forward]

end Reuse

abbrev sumNested : Ty := .sum (.prod nested unary) (.arr unary (.sum unary .base))

theorem sum_nested_roundtrip (base : Rep.{0}) (v : (Old.encoding base sumNested).R) :
    backward base sumNested (forward base sumNested v) = v := backward_forward _ _ _

theorem sum_nested_roundtrip_new (base : Rep.{0}) (v : (New.encoding base sumNested).R) :
    forward base sumNested (backward base sumNested v) = v := forward_backward _ _ _

theorem non_surjective_sum_roundtrip
    (v : (Old.encoding Examples.RecursiveCarrierComparison.OffImage.base sumNested).R) :
    backward _ sumNested (forward _ sumNested v) = v := backward_forward _ _ _

def offImageNested :
    (Old.encoding Examples.RecursiveCarrierComparison.OffImage.base nested).R :=
  ⟨(id, id), fun _ => rfl⟩

theorem concrete_non_surjective_sum_roundtrip :
    backward Examples.RecursiveCarrierComparison.OffImage.base sumNested
      (forward Examples.RecursiveCarrierComparison.OffImage.base sumNested
        (.inl (offImageNested, Examples.RecursiveCarrierComparison.OffImage.oldIdentity))) =
      .inl (offImageNested, Examples.RecursiveCarrierComparison.OffImage.oldIdentity) :=
  backward_forward _ _ _

namespace Tagged
open Examples.ExecutableHigherOrder (base chosenBase chosen_eq meaning originalPrimitives)
open Examples.RecursiveCarrierComparison (arithmeticBridge oldChosen chosenBridge)

def pairClosure (n : Nat × Bool) :=
  (compileRealization base (bridgePrimitives originalPrimitives arithmeticBridge) pairSource).value
    (((), n), plusTwo)

def chosenPairClosure (n : Nat × Bool) :=
  (compileRealization chosenBase (bridgePrimitives oldChosen chosenBridge) pairSource).value
    (((), n), chosenPlusTwo)

def runPair (n x : Nat × Bool) : (Nat × Bool) × (Nat × Bool) :=
  ((pairClosure n).1.impl x, (pairClosure n).2.impl x)

def runChosenPair (n x : Nat × Bool) : (Nat × Bool) × (Nat × Bool) :=
  ((chosenPairClosure n).1.impl x, (chosenPairClosure n).2.impl x)

theorem pair_selected_tags (n x : Nat × Bool) :
    runPair n x = ((n.1 + x.1 + 2, !n.2), (n.1 + (n.1 + x.1 + 2) + 2, !n.2)) := rfl

theorem chosen_pair_selected_tags (n x : Nat × Bool) :
    runChosenPair n x =
      ((n.1 + x.1 + 2, !n.2), (n.1 + (n.1 + x.1 + 2) + 2, !n.2)) := rfl

theorem chosen_pair_recovery (n : Nat × Bool) :
    backward chosenBase (.prod unary unary) (chosenPairClosure n) =
      (compile (SquareCompiler.target chosenBase oldChosen) pairSource).impl
        (backward chosenBase (context [unary, .base]) (((), n), chosenPlusTwo)) :=
  pair_recovery oldChosen chosenBridge (((), n), chosenPlusTwo)

theorem chosen_pair_full_meaning (n : Nat × Bool) :
    (New.encoding chosenBase (.prod unary unary)).decode (chosenPairClosure n) =
      (fun (x : Nat) => n.1 + x + 2, fun (x : Nat) => n.1 + (n.1 + x + 2) + 2) := by
  simpa [chosenPairClosure, chosenPlusTwo, chosenBase, meaning, chosen_eq, Erased.out_mk] using
    pair_semantics oldChosen chosenBridge n chosenPlusTwo

#guard runPair (3, false) (4, true) == ((9, true), (14, true))
#guard runPair (1, true) (2, false) == ((5, false), (8, false))
#guard runChosenPair (3, false) (4, true) == ((9, true), (14, true))
#guard runChosenPair (1, true) (2, false) == ((5, false), (8, false))
end Tagged

end RealizationAuthorTrial.HC
