import SquareKit.ExecutableSquareCompiler

/-! Captured and returned functions using the existing typed source compiler.
The tag is operational data forgotten by the arbitrary base decoder. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Examples.ExecutableHigherOrder
open CategoricalCompiler Squares SquareKit
open ExecutableRealization ExecutableFunction ExecutableSquareCompiler

abbrev base : Rep := ⟨Nat × Bool, Nat, Prod.fst⟩
noncomputable def chosen (n : Nat) : Nat := Classical.choose (show ∃ m, m = n from ⟨n, rfl⟩)
theorem chosen_eq (n : Nat) : chosen n = n := Classical.choose_spec (show ∃ m, m = n from ⟨n, rfl⟩)
noncomputable def meaning : {a b : Ty} → Arithmetic a b → Val Nat a → Val Nat b
  | _, _, .lit n => fun _ => chosen n
  | _, _, .add => fun p => chosen (p.1 + p.2)
  | _, _, .mul => fun p => chosen (p.1 * p.2)

def primitives : Primitives base Arithmetic meaning where
  impl := fun p => match p with
    | .lit n => fun _ => (n, false)
    | .add => fun p => (p.1.1 + p.2.1, !p.1.2)
    | .mul => fun p => (p.1.1 * p.2.1, p.2.2)
  correct := by intro a b p x; cases p <;> simp [encoding, base, meaning, chosen_eq]

noncomputable def originalPrimitives : SquareCompiler.PrimitiveImpl base Arithmetic meaning where
  impl := fun p => match p with
    | .lit n => fun _ => (n, false)
    | .add => fun p => (p.1.1 + p.2.1, !p.1.2)
    | .mul => fun p => (p.1.1 * p.2.1, p.2.2)
  correct := by intro a b p x; cases p <;> simp [SquareCompiler.objectInterp,
    SquareCompiler.encoding, SquareCompiler.Encoding.asRep, base, meaning, chosen_eq]

/-- Return a function after capturing a nontrivial tagged environment. -/
def returned (n : Nat) (tag : Bool) : Function base base :=
  (compileRealization base primitives lambdaExample).value ((), (n, tag))

def runCaptured (n x : Nat) : Nat × Bool := (returned n false).impl (x, true)

/-- The checked compiler theorem supplies correctness; the source meaning is simplified. -/
theorem returned_correct (n x : Nat) (tag inputTag : Bool) :
    base.decode ((returned n tag).impl (x, inputTag)) = n + x := by
  have h := ExecutableSquareCompiler.compile_apply_commutes base primitives lambdaExample
    ((), (n, tag)) (x, inputTag)
  simpa [returned, lambdaExample, eval, lookup, meaning, chosen_eq, encoding,
    base] using h

/-- Higher-order arguments and returned higher-order results are recursively represented. -/
def twice : Term Arithmetic [] (.arr (.arr .base .base) (.arr .base .base)) :=
  .lam (.lam (.app (.var (.there .here))
    (.app (.var (.there .here)) (.var .here))))

def runTwice (n x : Nat) : Nat :=
  ((((compileRealization base primitives twice).value ()).impl (returned n false)).impl
    (x, true)).1

def runComposed (n x : Nat) : Nat :=
  ((returned 3 true).comp (returned n false)).impl (x, true) |>.1

def runCase (left : Bool) : Nat :=
  ((compileRealization base primitives capturedCase).value
    (((), (7, true)), if left then Sum.inl (3, false) else Sum.inr (3, true))).1

def runLet : Nat := ((compileRealization base primitives letExample).value ((), (7, false))).1

#guard runCaptured 7 5 == (12, true)
#guard runTwice 7 5 == 19
#guard runComposed 7 5 == 15
#guard runCase true == 10
#guard runCase false == 21
#guard runLet == 98

noncomputable def chosenBase : Rep := ⟨Nat × Bool, Nat, fun p => chosen p.1⟩
def chosenPrimitives : Primitives chosenBase Arithmetic meaning where
  impl := fun p => match p with
    | .lit n => fun _ => (n, false)
    | .add => fun p => (p.1.1 + p.2.1, !p.1.2)
    | .mul => fun p => (p.1.1 * p.2.1, p.2.2)
  correct := by
    intro a b p x
    cases p <;> simp [encoding, chosenBase, meaning, chosen_eq]

def runChosenDecoder (n x : Nat) : Nat :=
  (((compileRealization chosenBase chosenPrimitives lambdaExample).value
    ((), (n, false))).impl (x, true)).1
#guard runChosenDecoder 7 5 == 12

/-- Full semantic functions disagree away from the image of the decoder. -/
abbrev onlyFalse : Rep := ⟨Unit, Bool, fun _ => false⟩
abbrev exactBool : Rep := ⟨Bool, Bool, id⟩

def constantFalse : Function onlyFalse exactBool :=
  ⟨fun _ => false, Erased.mk (fun _ => false), fun _ => by simp [exactBool]⟩
def semanticIdentity : Function onlyFalse exactBool :=
  ⟨fun _ => false, Erased.mk id, fun _ => by simp [exactBool, onlyFalse]⟩

theorem same_execution_distinct_semantics :
    constantFalse.impl = semanticIdentity.impl ∧ constantFalse ≠ semanticIdentity := by
  constructor
  · rfl
  · intro h
    have h' := congrArg (fun f : Function onlyFalse exactBool => f.spec.out true) h
    simp [constantFalse, semanticIdentity, Erased.out_mk] at h'

/-- The old arbitrary-decoder obstruction is retained through full recovery. -/
theorem incompatible_identity (f : Function Squares.forgetBool exactBool)
    (h : ∀ b, f.impl b = b) : False :=
  Squares.no_boolean_identity_square
    ⟨f.impl, f.spec.out, f.commutes⟩ h

/-- Reusing the semantic edge for execution needs this additional evidence. -/
def semanticEvidence : Realization (fun f : Function onlyFalse exactBool => f.spec.out) :=
  ⟨Erased.mk semanticIdentity, id, by simp [semanticIdentity, Erased.out_mk]⟩
#guard semanticEvidence.value true

example (n x : Nat) :
    base.decode ((returned n false).impl (x, true)) =
      base.decode (((compile (SquareCompiler.target base originalPrimitives)
        lambdaExample).impl ((), (n, false))).val.1 (x, true)) :=
  original_apply_agrees base primitives originalPrimitives lambdaExample
    ((), (n, false)) ((), (n, false)) (x, true) (x, true) rfl rfl

/-- A direct library caller uses the same primitive and currying operation. -/
def directReturned (n : Nat) : Function base base :=
  (ExecutableFunction.curry (X := base) (A := base) (B := base) (ExecutableSquareCompiler.primitive primitives Arithmetic.add)).value (n, false)

theorem direct_returned_correct (n x : Nat) :
    base.decode ((directReturned n).impl (x, true)) = n + x := by
  simpa [directReturned, ExecutableFunction.curry, ExecutableSquareCompiler.primitive,
    meaning, chosen_eq, base, Erased.out_mk] using
    (directReturned n).commutes (x, true)

/-- Any represented function, including a captured one, can be iterated. -/
theorem twice_correct (f : Function base base) (x : base.R) :
    base.decode ((((compileRealization base primitives twice).value ()).impl f).impl x) =
      f.spec.out (f.spec.out (base.decode x)) := by
  have h := compile_apply_commutes base primitives twice () f
  exact ((((compileRealization base primitives twice).value ()).impl f).commutes x).trans
    (congrFun h (base.decode x))

/-- A semantic edge can be reused in a lower square under explicit agreement. -/
noncomputable def lower (n : Nat) : Square (Rep.mk Nat Nat (fun x => x * 2))
    (Rep.mk Nat Nat (fun x => x * 2)) where
  impl := fun x => chosen (n + x)
  spec := fun x => n * 2 + x
  commutes := by intro x; simp [chosen_eq, Nat.add_mul]

theorem lower_matches (n x : Nat) : (returned n false).spec.out x = (lower n).impl x := by
  have h := compile_commutes base primitives lambdaExample ((), (n, false))
  simpa [returned, lambdaExample, eval, lookup, encoding, meaning, base,
    SquareCompiler.taggedNat, lower] using congrFun h x

def verticallyCompared (n : Nat) := (returned n false).vertical
  (fun x => x * 2) (fun x => x * 2) (Erased.mk (lower n))
  (by intro x; simpa only [Erased.out_mk] using lower_matches n x)

theorem verticallyCompared_correct (n x : Nat) :
    ((verticallyCompared n).impl (x, true)).1 * 2 = n * 2 + x * 2 := by
  have h := (returned n false).vertical_commutes
    (fun x => x * 2) (fun x => x * 2) (Erased.mk (lower n))
    (by intro x; simpa only [Erased.out_mk] using lower_matches n x) (x, true)
  simpa [verticallyCompared, Function.vertical_apply, base,
    lower, Erased.out_mk] using h

#guard (directReturned 7).impl (5, true) == (12, true)
#guard @BEq.beq (Nat × Bool) _ ((verticallyCompared 7).impl (5, true)) (12, true)

end Examples.ExecutableHigherOrder

/-! Independently authored frozen-API caller. Only the namespace and IO driver
were adapted for retention; its mathematical cases are unchanged. -/
open CategoricalCompiler Squares
open SquareKit.ExecutableFunction
open SquareKit.ExecutableSquareCompiler
namespace Examples.ExecutableHigherOrder.IndependentCaller
-- The Bool tag is runtime data forgotten by observation.
def base : Rep := ⟨Nat × Bool, Nat, Prod.fst⟩
noncomputable def hidden (k : Nat) : Nat → Nat :=
  Classical.choose (show ∃ f : Nat → Nat, f = fun n => k * n + 1 from ⟨_, rfl⟩)
theorem hidden_eq (k : Nat) : hidden k = fun n => k * n + 1 :=
  Classical.choose_spec (show ∃ f : Nat → Nat, f = fun n => k * n + 1 from ⟨_, rfl⟩)
def represented (k : Nat) : Function base base where
  impl := fun x => (k * x.1 + 1, !x.2)
  spec := Erased.mk (hidden k)
  commutes := by intro x; simp [base, hidden_eq]
inductive Prim : Ty → Ty → Type where
  | add : Prim (.prod .base .base) .base
def meaning : {a b : Ty} → Prim a b → Val Nat a → Val Nat b
  | _, _, .add => fun p => p.1 + p.2
def primitives : Primitives base Prim meaning where
  impl := fun {a b} p => match p with
    | .add => fun p => (p.1.1 + p.2.1, p.1.2)
  correct := by intro a b p x; cases p; rfl
-- The function and scalar are captured before the later argument arrives.
def term : Term Prim [.base, .arr .base .base] (.arr .base .base) :=
  .lam (.app (.var (.there (.there .here)))
    (.prim .add (.pair (.var (.there .here)) (.var .here))))
@[macro_inline] def closure (k s : Nat) :=
  (compileRealization base primitives term).value (((), represented k), (s, true))
theorem result (k s x : Nat) (tag : Bool) :
    ((closure k s).impl (x, tag)).1 = k * (s + x) + 1 := by
  have h := compile_apply_commutes base primitives term
    (((), represented k), (s, true)) (x, tag)
  change ((closure k s).impl (x, tag)).1 = (represented k).spec.out (s + x) at h
  simpa only [represented, Erased.out_mk, hidden_eq] using h
-- Independent arithmetic: 3*(4+5)+1=28; 5*(2+7)+1=46.
example : ((closure 3 4).impl (5, false)).1 = 28 := result 3 4 5 false
example : ((closure 5 2).impl (7, true)).1 = 46 := result 5 2 7 true
-- Reverse order gives 3*5+1+4=20 and 5*7+1+2=38.
example : ((closure 3 4).impl (5, false)).1 ≠ 20 := by rw [result]; decide
example : ((closure 5 2).impl (7, true)).1 ≠ 38 := by rw [result]; decide
example (k s x : Nat) :
    ((closure k s).impl (x, false)).1 = ((closure k s).impl (x, true)).1 := by
  rw [result, result]
example (k s : Nat) : retain (closure k s).recover = closure k s := retain_recover _
example (k s : Nat) : (retain (closure k s).recover).recover = (closure k s).recover :=
  recover_retain _
example (k s : Nat) : (closure k s).recover.val.1 = (closure k s).impl := rfl
example (k s : Nat) : (closure k s).recover.val.2 = (closure k s).spec.out := rfl
example (k s : Nat) (x : Nat × Bool) :
    base.decode ((closure k s).recover.val.1 x) =
      (closure k s).recover.val.2 (base.decode x) := (closure k s).recover.property x
end Examples.ExecutableHigherOrder.IndependentCaller
