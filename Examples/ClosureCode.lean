import SquareKit.ClosureCode
import Examples.RecursiveCarrierComparison

/-! Explicit-code clients reuse the #783 independent caller and arithmetic
sources. Expected arithmetic and wrong-order controls come from that caller. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Examples.ClosureCode
open CategoricalCompiler Squares SquareKit SquareKit.ClosureCode
namespace Caller
open ExecutableHigherOrder.IndependentCaller

abbrev V := Value (Nat × Bool) Prim

def operations : Operations (Nat × Bool) Prim where
  exec := fun p x => match p, x with
    | .add, .pair (.base x) (.base y) => .base (x.1 + y.1, x.2)
  tariff := fun _ _ => 1

theorem correct : Correct operations Prod.fst meaning := by
  intro a b p x
  cases p
  cases x with
  | pair x y => cases x; cases y; rfl

theorem total : Total operations := by
  intro a b p x hx
  cases p
  trivial

/-- With captured 1 and argument x, this code computes k*x+1. Constants and
functions are explicit data; k selects a finite code tree at construction. -/
def affineCode : Nat → Code Prim (.prod .base .base) .base
  | 0 => .fst
  | k + 1 => .comp (.primitive .add) (.pair (affineCode k) .snd)

theorem affine_meaning (k x : Nat) :
    run meaning (affineCode k) (1, x) = k * x + 1 := by
  induction k with
  | zero => simp [affineCode, run]
  | succ k ih => simp [affineCode, run, meaning, ih, Nat.succ_mul, Nat.add_assoc,
    Nat.add_comm]

def represented (k : Nat) : V (.arr .base .base) :=
  .closure (affineCode k) (.base (1, true))

theorem represented_decode (k : Nat) :
    (represented k).decode Prod.fst meaning = hidden k := by
  rw [hidden_eq]
  funext x
  exact affine_meaning k x

def environment (k s : Nat) : V (context [.base, .arr .base .base]) :=
  .pair (.pair .unit (represented k)) (.base (s, true))

def returned (k s : Nat) := execute operations 64 (compile (rawTarget Prim) term) (environment k s)

def invoke (fuel k s x : Nat) : Option (Nat × Bool × Trace × Trace) := do
  let (f, creation) ← returned k s
  let (.base y, application) ← execute operations fuel .apply (.pair f (.base (x, false)))
  pure (y.1, y.2, creation, application)

/-- The whole-source theorem handles the captured environment. The application
derivation then invokes its body. Both statements retain complete decoding. -/
theorem result {k s x n : Nat} {f : V (.arr .base .base)} {y : V .base} {tc ta : Trace}
    (hc : returned k s = some (f, tc))
    (ha : execute operations n .apply (.pair f (.base (x, false))) = some (y, ta)) :
    y.decode Prod.fst meaning = k * (s + x) + 1 := by
  have hf := compile_correct correct term hc
  have hy := (execute_derivation ha).sound correct
  change y.decode Prod.fst meaning = f.decode Prod.fst meaning x at hy
  rw [hy, hf]
  simpa [term, eval, lookup, environment, Value.decode, represented, affine_meaning,
    meaning] using affine_meaning k (s + x)

theorem independent_agrees {k s x n : Nat} {f : V (.arr .base .base)}
    {y : V .base} {tc ta : Trace}
    (hc : returned k s = some (f, tc))
    (ha : execute operations n .apply (.pair f (.base (x, false))) = some (y, ta)) :
    y.decode Prod.fst meaning =
      ((ExecutableHigherOrder.IndependentCaller.closure k s).impl (x, false)).1 := by
  rw [result hc ha, ExecutableHigherOrder.IndependentCaller.result]

example (t : Term Prim Γ a) (ρ : V (context Γ)) :
    ∃ y tr, (∀ n, tr.height ≤ n →
      execute operations n (compile (rawTarget Prim) t) ρ = some (y, tr)) ∧
      y.decode Prod.fst meaning = eval meaning t (ρ.decode Prod.fst meaning) :=
  compile_simulation correct total t ρ

def summary (fuel k s x : Nat) : Option (Nat × Bool) :=
  (invoke fuel k s x).map fun p => (p.1, p.2.1)

#guard summary 64 3 4 5 == some (28, true)
#guard summary 64 5 2 7 == some (46, true)
#guard summary 64 3 4 5 != some (20, true)
#guard summary 64 5 2 7 != some (38, true)
-- Exchange the captured scalar and later argument of the affine function:
#guard summary 64 4 3 5 == some (33, true)
#guard summary 64 4 3 5 != summary 64 3 4 5
#guard summary 0 3 4 5 == none

def inspectReturned (k s : Nat) : String :=
  match returned k s with
  | none => "fuel exhausted"
  | some (f, _) => f.inspect (fun p => s!"{p.1}:{p.2}") (fun _ => "add")

/-- Apply the captured function before adding the captured scalar. -/
def wrongOrder : Term Prim [.base, .arr .base .base] (.arr .base .base) :=
  .lam (.prim .add (.pair
    (.app (.var (.there (.there .here))) (.var .here))
    (.var (.there .here))))

def wrong (reverseCaptures : Bool) (k s x : Nat) : Option Nat := do
  let ρ : V (context [.base, .arr .base .base]) :=
    if reverseCaptures then
      .pair (.pair .unit (.closure (affineCode k) (.base (s, true)))) (.base (1, true))
    else environment k s
  let (f, _) ← execute operations 64
    (compile (rawTarget Prim) (if reverseCaptures then term else wrongOrder)) ρ
  let (.base y, _) ← execute operations 64 .apply (.pair f (.base (x, false)))
  pure y.1

#guard wrong false 3 4 5 == some 20
#guard wrong false 5 2 7 == some 38
#guard wrong true 3 4 5 == some 22
#guard wrong true 5 2 7 == some 42

/-- The captured value is retained exactly, including its Boolean witness. -/
example (k s : Nat) :
    returned k s = some
      (.closure (compile (rawTarget Prim)
        (.app (.var (.there (.there .here)))
          (.prim .add (.pair (.var (.there .here)) (.var .here))))) (environment k s),
        .leaf (.create (environment k s).cells)) := rfl

example : (environment 3 4).cells = 6 := rfl
example : (Trace.leaf (.create (environment 3 4).cells)).creations = 1 := rfl
example : (Trace.leaf (.create (environment 3 4).cells)).stored = 6 := rfl

example {n x : Nat} {y : V .base} {tr : Trace} {f : V (.arr .base .base)}
    (h : execute operations n .apply (.pair f (.base (x, false))) = some (y, tr)) :
    tr.creations + tr.applications + tr.primitiveCalls ≤ tr.steps ∧
      tr.steps + 1 ≤ 2 ^ n :=
  ⟨tr.event_counts, execute_bound h⟩

end Caller

namespace ArithmeticClient
open ExecutableHigherOrder
abbrev V := Value (Nat × Bool) Arithmetic

def operations : Operations (Nat × Bool) Arithmetic where
  exec := fun p x => match p, x with
    | .lit n, .unit => .base (n, false)
    | .add, .pair (.base x) (.base y) => .base (x.1 + y.1, !x.2)
    | .mul, .pair (.base x) (.base y) => .base (x.1 * y.1, y.2)
  tariff := fun _ _ => 1

theorem correct : Correct operations Prod.fst meaning := by
  intro a b p x
  cases p with
  | lit n => cases x; simp [operations, Value.decode, meaning, chosen_eq]
  | add => cases x with | pair x y =>
      cases x; cases y; simp [operations, Value.decode, meaning, chosen_eq]
  | mul => cases x with | pair x y =>
      cases x; cases y; simp [operations, Value.decode, meaning, chosen_eq]

theorem total : Total operations := by
  intro a b p x hx
  cases p <;> trivial

def scalar (v : V .base) : Nat × Bool := match v with | .base x => x

def runSource (t : Term Arithmetic Γ .base) (ρ : V (context Γ)) :=
  (execute operations 128 (compile (rawTarget Arithmetic) t) ρ).map fun p => scalar p.1

def runCase (left : Bool) := runSource capturedCase
  (.pair (.pair .unit (.base (7, true)))
    (if left then .inl (.base (3, false)) else .inr (.base (3, true))))

def runLet := runSource letExample (.pair .unit (.base (7, false)))

/-- The inner x shadows the older x. The outer scalar remains captured. -/
def shadow : Term Arithmetic [.base] .base :=
  .letE (.prim (.lit 9) .unit)
    (.app (.lam (.prim .add (.pair (.var (.there (.there .here))) (.var .here))))
      (.prim (.lit 5) .unit))

def nested : Term Arithmetic [.base] .base :=
  .app (.app (Term.rename (Γ := []) (Δ := [.base]) (fun {_} v => nomatch v) twice)
    lambdaExample) (.prim (.lit 5) .unit)

def runNested := runSource nested (.pair .unit (.base (7, false)))
def runShadow := runSource shadow (.pair .unit (.base (7, true)))

#guard (runCase true).map Prod.fst == some 10
#guard (runCase false).map Prod.fst == some 21
#guard (runLet).map Prod.fst == some 98
#guard (runNested).map Prod.fst == some 19
#guard (runShadow).map Prod.fst == some 12
#guard (runShadow).map Prod.fst != some 14

example (t : Term Arithmetic Γ a) (ρ : V (context Γ)) :
    ∃ y tr, (∀ n, tr.height ≤ n →
      execute operations n (compile (rawTarget Arithmetic) t) ρ = some (y, tr)) ∧
      y.decode Prod.fst meaning = eval meaning t (ρ.decode Prod.fst meaning) :=
  compile_simulation correct total t ρ

example (n : Nat) (tag : Bool) {fuel : Nat} {f : V (.arr .base .base)} {tr : Trace}
    (h : execute operations fuel (compile (rawTarget Arithmetic) lambdaExample)
      (.pair .unit (.base (n, tag))) = some (f, tr)) :
    f.decode Prod.fst meaning =
      (ExecutableSquareCompiler.encoding base (.arr .base .base)).decode
        (Examples.RecursiveCarrierComparison.captured n tag) :=
  compare_old correct originalPrimitives Examples.RecursiveCarrierComparison.arithmeticBridge
    lambdaExample (.pair .unit (.base (n, tag))) ((), (n, tag)) rfl h

theorem chosen_correct : Correct operations (fun p => chosen p.1) meaning := by
  have hd : (fun p : Nat × Bool => chosen p.1) = Prod.fst := funext fun p => chosen_eq p.1
  rw [hd]
  exact @correct

example (t : Term Arithmetic Γ a) (ρ : V (context Γ)) :
    ∃ y tr, (∀ n, tr.height ≤ n →
      execute operations n (compile (rawTarget Arithmetic) t) ρ = some (y, tr)) ∧
      y.decode (fun p => chosen p.1) meaning =
        eval meaning t (ρ.decode (fun p => chosen p.1) meaning) :=
  compile_simulation chosen_correct total t ρ

end ArithmeticClient

namespace Obstruction
open SquareKit.RecursiveCarrierComparison
open Examples.RecursiveCarrierComparison

/-- Factoring an old function through only its runtime edge cannot restore the
off-image witness by encoding that edge as explicit closure data. This reuses
#796's exact selected-runtime obstruction, without weakening the observer. -/
theorem no_runtime_encoding_inspector {X : Type}
    (encode : (OffImage.base.R → OffImage.base.R) → X) :
    ¬ ∃ inspect : X → OffImage.base.R,
      ∀ f : (New.encoding OffImage.base (.arr .base .base)).R,
        inspect (encode f.impl) =
          (transport (SquareCompiler.primitiveSquare OffImage.inspector .inspect)).impl f := by
  rintro ⟨inspect, h⟩
  exact OffImage.no_runtime_only_inspector ⟨fun f => inspect (encode f), h⟩

example (encode : (OffImage.base.R → OffImage.base.R) →
    Value OffImage.base.R OffImage.Inspect (.arr .base .base)) :
    ¬ ∃ inspect : Value OffImage.base.R OffImage.Inspect (.arr .base .base) → OffImage.base.R,
      ∀ f : (New.encoding OffImage.base (.arr .base .base)).R,
        inspect (encode f.impl) =
          (transport (SquareCompiler.primitiveSquare OffImage.inspector .inspect)).impl f :=
  no_runtime_encoding_inspector encode

example : Related OffImage.base (.arr .base .base) OffImage.oldZero OffImage.newIdentity ∧
    ¬ Observed OffImage.base (.arr .base .base) OffImage.oldZero OffImage.newIdentity :=
  OffImage.related_but_not_observed

end Obstruction
end Examples.ClosureCode
