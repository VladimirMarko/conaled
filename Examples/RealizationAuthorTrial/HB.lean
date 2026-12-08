import Examples.RecursiveCarrierComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace RealizationAuthorTrial.HB

open CategoricalCompiler Squares SquareKit
open SquareKit.RecursiveCarrierComparison

abbrev Endo : Ty := .arr .base .base
abbrev Nested : Ty := .arr Endo Endo

/-- Capture n, then f, and return x ↦ f (n + x). -/
def nested : Term Arithmetic [.base] Nested :=
  .lam (.lam (.app (.var (.there .here))
    (.prim .add (.pair (.var (.there (.there .here))) (.var .here)))))

section ArbitraryDecoder

variable (base : Rep.{0})
variable {meaning : {a b : Ty} → Arithmetic a b → Val base.S a → Val base.S b}
variable (Q : SquareCompiler.PrimitiveImpl base Arithmetic meaning)

theorem nested_preservation (n : base.R) :
    ((compile (SquareCompiler.target base Q) nested).impl ((), n)).val.2 =
      fun f x => f (meaning .add (base.decode n, x)) :=
  SquareCompiler.compile_commutes base Q nested ((), n)

theorem nested_exact_transport (r : PrimitiveBridge Q) (n : base.R) :
    (ExecutableSquareCompiler.compileRealization base (bridgePrimitives Q r) nested).value
        (forward base (context [.base]) ((), n)) =
      forward base Nested ((compile (SquareCompiler.target base Q) nested).impl ((), n)) :=
  compile_forward Q r nested ((), n)

theorem nested_roundtrip (n : base.R) :
    backward base Nested
      (forward base Nested ((compile (SquareCompiler.target base Q) nested).impl ((), n))) =
        (compile (SquareCompiler.target base Q) nested).impl ((), n) :=
  backward_forward base Nested _

theorem nested_transport_semantics (n : base.R) :
    (forward base Nested
      ((compile (SquareCompiler.target base Q) nested).impl ((), n))).spec.out =
        fun f x => f (meaning .add (base.decode n, x)) :=
  (forward_spec base Endo Endo _).trans (nested_preservation base Q n)

theorem nested_recover_selected (r : PrimitiveBridge Q) (n : base.R) :
    backward base Nested
      ((ExecutableSquareCompiler.compileRealization base (bridgePrimitives Q r) nested).value
        (forward base (context [.base]) ((), n))) =
          (compile (SquareCompiler.target base Q) nested).impl ((), n) := by
  rw [nested_exact_transport, backward_forward]

end ArbitraryDecoder

open Examples.ExecutableHigherOrder (chosenBase chosen_eq)
open Examples.RecursiveCarrierComparison (oldChosen chosenBridge arithmeticBridge)

noncomputable def chosenNested (n : Nat × Bool) :
    (SquareCompiler.encoding chosenBase Nested).R :=
  (compile (SquareCompiler.target chosenBase oldChosen) nested).impl ((), n)

theorem chosen_nested_semantics (n : Nat × Bool) :
    (chosenNested n).val.2 = fun (f : Nat → Nat) x => f (n.1 + x) := by
  have h := nested_preservation chosenBase oldChosen n
  change (chosenNested n).val.2 = (fun (f : Nat → Nat) x =>
    f (Examples.ExecutableHigherOrder.chosen
      (Examples.ExecutableHigherOrder.chosen n.1 + x))) at h
  simpa only [chosen_eq] using h

theorem chosen_nested_comparison (n : Nat × Bool) :
    (ExecutableSquareCompiler.compileRealization chosenBase
      (bridgePrimitives oldChosen chosenBridge) nested).value ((), n) =
        forward chosenBase Nested (chosenNested n) :=
  nested_exact_transport chosenBase oldChosen chosenBridge n

theorem tagged_nested_comparison (n : Nat × Bool) :
    (ExecutableSquareCompiler.compileRealization Examples.ExecutableHigherOrder.base
      (bridgePrimitives Examples.ExecutableHigherOrder.originalPrimitives arithmeticBridge)
      nested).value ((), n) =
    forward Examples.ExecutableHigherOrder.base Nested
      ((compile (SquareCompiler.target Examples.ExecutableHigherOrder.base
        Examples.ExecutableHigherOrder.originalPrimitives) nested).impl ((), n)) :=
  nested_exact_transport _ _ arithmeticBridge n

/-- Local runtime extraction for the old enriched compiler. -/
def closureCode (n : Nat × Bool) (f : Nat × Bool → Nat × Bool)
    (x : Nat × Bool) : Nat × Bool :=
  f (n.1 + x.1, !n.2)

theorem closureCode_exact (n : Nat × Bool) (f : FunctionRep chosenBase chosenBase) :
    closureCode n f.val.1 = ((chosenNested n).val.1 f).val.1 := rfl

def addTwoCode (x : Nat × Bool) : Nat × Bool := (x.1 + 2, x.2)

def addTwo : FunctionRep chosenBase chosenBase :=
  ⟨(addTwoCode, fun (x : Nat) => x + 2), by
    intro x
    simp [chosenBase, addTwoCode, chosen_eq]⟩

def runFirst (n x : Nat × Bool) : Nat × Bool := closureCode n addTwoCode x

theorem runFirst_exact (n x : Nat × Bool) :
    runFirst n x = ((chosenNested n).val.1 addTwo).val.1 x := rfl

theorem first_case_one : runFirst (3, false) (4, true) = (9, true) := rfl
theorem first_case_two : runFirst (1, true) (2, false) = (5, false) := rfl

theorem first_selected_tags (n x : Nat × Bool) :
    ((chosenNested n).val.1 addTwo).val.1 x = (n.1 + x.1 + 2, !n.2) := rfl

theorem non_surjective_roundtrip
    (f : (Old.encoding Examples.RecursiveCarrierComparison.OffImage.base Nested).R) :
    backward Examples.RecursiveCarrierComparison.OffImage.base Nested
      (forward Examples.RecursiveCarrierComparison.OffImage.base Nested f) = f :=
  backward_forward _ _ _

theorem decoder_not_surjective :
    ¬ Function.Surjective Examples.RecursiveCarrierComparison.OffImage.base.decode := by
  intro h
  obtain ⟨x, hx⟩ := h 1
  exact Nat.zero_ne_one hx

/-! Second use: f and n are captured once; the let-bound closure is shared. -/

abbrev Bundle : Ty := .arr Endo (.prod Endo Endo)

def bundled : Term Arithmetic [.base] Bundle :=
  .lam (.letE
    (.lam (.app (.var (.there .here))
      (.prim .add (.pair (.var (.there (.there .here))) (.var .here)))))
    (.pair (.var .here)
      (.lam (.app (.var (.there .here))
        (.app (.var (.there .here)) (.var .here))))))

section ArbitraryReuse

variable (base : Rep.{0})
variable {meaning : {a b : Ty} → Arithmetic a b → Val base.S a → Val base.S b}
variable (Q : SquareCompiler.PrimitiveImpl base Arithmetic meaning)

theorem bundled_preservation (n : base.R) :
    ((compile (SquareCompiler.target base Q) bundled).impl ((), n)).val.2 =
      fun f =>
        (fun x => f (meaning .add (base.decode n, x)),
         fun x => f (meaning .add (base.decode n,
           f (meaning .add (base.decode n, x))))) :=
  SquareCompiler.compile_commutes base Q bundled ((), n)

theorem bundled_exact_transport (r : PrimitiveBridge Q) (n : base.R) :
    (ExecutableSquareCompiler.compileRealization base (bridgePrimitives Q r) bundled).value
        (forward base (context [.base]) ((), n)) =
      forward base Bundle ((compile (SquareCompiler.target base Q) bundled).impl ((), n)) :=
  compile_forward Q r bundled ((), n)

theorem bundled_roundtrip (n : base.R) :
    backward base Bundle
      (forward base Bundle ((compile (SquareCompiler.target base Q) bundled).impl ((), n))) =
        (compile (SquareCompiler.target base Q) bundled).impl ((), n) :=
  backward_forward base Bundle _

theorem bundled_transport_semantics (n : base.R) :
    (forward base Bundle
      ((compile (SquareCompiler.target base Q) bundled).impl ((), n))).spec.out =
        fun f =>
          (fun x => f (meaning .add (base.decode n, x)),
           fun x => f (meaning .add (base.decode n,
             f (meaning .add (base.decode n, x))))) :=
  (forward_spec base Endo (.prod Endo Endo) _).trans (bundled_preservation base Q n)

theorem bundled_applied_preservation (n : base.R)
    (f : (Old.encoding base Endo).R) :
    let p := ((compile (SquareCompiler.target base Q) bundled).impl ((), n)).val.1 f
    (p.1.val.2, p.2.val.2) =
      (fun x => f.val.2 (meaning .add (base.decode n, x)),
       fun x => f.val.2 (meaning .add (base.decode n,
         f.val.2 (meaning .add (base.decode n, x))))) :=
  SquareCompiler.compile_apply_commutes base Q bundled ((), n) f

theorem bundled_applied_exact (r : PrimitiveBridge Q) (n : base.R)
    (f : (Old.encoding base Endo).R) :
    ((ExecutableSquareCompiler.compileRealization base (bridgePrimitives Q r) bundled).value
      (forward base (context [.base]) ((), n))).impl (forward base Endo f) =
    forward base (.prod Endo Endo)
      (((compile (SquareCompiler.target base Q) bundled).impl ((), n)).val.1 f) := by
  rw [bundled_exact_transport, forward_apply, backward_forward]

theorem bundled_recover_selected (r : PrimitiveBridge Q) (n : base.R) :
    backward base Bundle
      ((ExecutableSquareCompiler.compileRealization base (bridgePrimitives Q r) bundled).value
        (forward base (context [.base]) ((), n))) =
          (compile (SquareCompiler.target base Q) bundled).impl ((), n) := by
  rw [bundled_exact_transport, backward_forward]

end ArbitraryReuse

noncomputable def chosenBundled (n : Nat × Bool) :
    (Old.encoding chosenBase Bundle).R :=
  (compile (SquareCompiler.target chosenBase oldChosen) bundled).impl ((), n)

theorem chosen_bundled_comparison (n : Nat × Bool) :
    (ExecutableSquareCompiler.compileRealization chosenBase
      (bridgePrimitives oldChosen chosenBridge) bundled).value ((), n) =
        forward chosenBase Bundle (chosenBundled n) :=
  bundled_exact_transport chosenBase oldChosen chosenBridge n

theorem chosen_bundled_semantics (n : Nat × Bool) :
    (chosenBundled n).val.2 = fun (f : Nat → Nat) =>
      (fun x => f (n.1 + x), fun x => f (n.1 + f (n.1 + x))) := by
  have h := bundled_preservation chosenBase oldChosen n
  change (chosenBundled n).val.2 = (fun (f : Nat → Nat) =>
    (fun x => f (Examples.ExecutableHigherOrder.chosen
      (Examples.ExecutableHigherOrder.chosen n.1 + x)),
     fun x => f (Examples.ExecutableHigherOrder.chosen
      (Examples.ExecutableHigherOrder.chosen n.1 +
        f (Examples.ExecutableHigherOrder.chosen
          (Examples.ExecutableHigherOrder.chosen n.1 + x)))))) at h
  simpa only [chosen_eq] using h

def bundleCode (n : Nat × Bool) (f : Nat × Bool → Nat × Bool) :
    (Nat × Bool → Nat × Bool) × (Nat × Bool → Nat × Bool) :=
  let g := closureCode n f
  (g, fun x => g (g x))

theorem bundleCode_exact (n : Nat × Bool) (f : FunctionRep chosenBase chosenBase) :
    bundleCode n f.val.1 =
      (((chosenBundled n).val.1 f).1.val.1, ((chosenBundled n).val.1 f).2.val.1) := rfl

def runReuse (n x : Nat × Bool) : (Nat × Bool) × (Nat × Bool) :=
  let p := bundleCode n addTwoCode
  (p.1 x, p.2 x)

theorem runReuse_exact (n x : Nat × Bool) :
    runReuse n x =
      (((chosenBundled n).val.1 addTwo).1.val.1 x,
       ((chosenBundled n).val.1 addTwo).2.val.1 x) := rfl

theorem reuse_case_one :
    runReuse (3, false) (4, true) = ((9, true), (14, true)) := rfl
theorem reuse_case_two :
    runReuse (1, true) (2, false) = ((5, false), (8, false)) := rfl

abbrev SumNested : Ty := .sum (.prod Nested Bundle) (.arr Endo (.sum Endo .base))

theorem sum_nested_roundtrip (base : Rep.{0}) (v : (Old.encoding base SumNested).R) :
    backward base SumNested (forward base SumNested v) = v :=
  backward_forward base SumNested v

theorem sum_nested_reverse_roundtrip (base : Rep.{0}) (v : (New.encoding base SumNested).R) :
    forward base SumNested (backward base SumNested v) = v :=
  forward_backward base SumNested v

def offImageNested :
    (Old.encoding Examples.RecursiveCarrierComparison.OffImage.base Nested).R :=
  ⟨(id, id), fun _ => rfl⟩

theorem inhabited_non_surjective_roundtrip :
    backward Examples.RecursiveCarrierComparison.OffImage.base (.sum Nested .base)
      (forward Examples.RecursiveCarrierComparison.OffImage.base (.sum Nested .base)
        (.inl offImageNested)) = .inl offImageNested :=
  backward_forward _ _ _

end RealizationAuthorTrial.HB
