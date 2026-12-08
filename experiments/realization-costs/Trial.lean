import Examples.StackRealization
import Examples.RelationalRealization
import Examples.RecursiveCarrierComparison
import Examples.SortingHead
import Applications.Resources.SortingHead
import Applications.Resources.CachedSortingHead

/-! Isolated matched clients. Production entrypoints and proofs are unchanged. -/
namespace RealizationCosts
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Stack
open FirstOrderCompiler StackMachine StackMachine.RealizationExamples

def source : Nat → Term Prim [.base] .base
  | 0 => .var .here
  | n + 1 => .prim .inc (source n)

-- Three facades consume exactly the same source and selected code recipe.
@[noinline] def direct (t : Term Prim Γ a) := compileCode t
@[noinline] def erased (t : Term Prim Γ a) := (compileRealization mathematical t).value
@[noinline] def indexed (t : Term Prim Γ a) := (IndexedCode.ofTerm mathematical t).value
@[noinline] def original (t : Term Prim Γ a) := (compile (target Prim execute) t).code

theorem erased_eq_direct (t : Term Prim Γ a) : erased t = direct t := rfl
theorem indexed_eq_direct (t : Term Prim Γ a) : indexed t = direct t := rfl
theorem original_eq_direct (t : Term Prim Γ a) : original t = direct t :=
  compile_code_independent execute unitMeaning t

theorem source_eval (n x : Nat) : eval execute (source n) ((), x) = x + n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [source, eval, execute, ih, Nat.add_assoc]

theorem arbitrary_tail (n x : Nat) (s : List Ty) (z : StackMachine.Stack Nat s) :
    run execute (erased (source n) s) (((), x), z) = (x + n, z) := by
  rw [erased_eq_direct]
  change run execute (compileCode (source n) s) (((), x), z) = _
  rw [compileCode_correct, source_eval]

-- Maintenance change 1: replace primitive execution, keeping code generation.
def executeShift (k : Nat) : {a b : Ty} → Prim a b → Val Nat a → Val Nat b
  | _, _, .inc, x => x + k
  | _, _, .add, x => x.1 + x.2

theorem changed_primitive (k : Nat) (t : Term Prim Γ a) (s : List Ty)
    (ρ : Val Nat (context Γ)) (z : StackMachine.Stack Nat s) :
    run (executeShift k) (erased t s) (ρ, z) = (eval (executeShift k) t ρ, z) :=
  compileCode_correct (executeShift k) t s ρ z

-- Changing an interpreter is distinct from changing the retained model.
-- Rebuild that model explicitly when the primitive meaning changes.
noncomputable def changedMeaning (k : Nat) :
    {a b : Ty} → Prim a b → Val Nat a → Val Nat b :=
  fun p x => Classical.choose
    (show ∃ y, y = executeShift k p x from ⟨executeShift k p x, rfl⟩)

theorem changed_meaning_correct (k : Nat) {a b : Ty} (p : Prim a b)
    (x : Val Nat a) : executeShift k p x = changedMeaning k p x :=
  (Classical.choose_spec
    (show ∃ y, y = executeShift k p x from ⟨executeShift k p x, rfl⟩)).symm

theorem changed_model_recovery (k : Nat) (t : Term Prim Γ a) :
    (compileRealization (changedMeaning k) t).recover =
      compile (target Prim (changedMeaning k)) t :=
  recover_compileRealization _ _

theorem changed_model_execution (k : Nat) (t : Term Prim Γ a) (s : List Ty)
    (ρ : Val Nat (context Γ)) (z : StackMachine.Stack Nat s) :
    run (executeShift k) ((compileRealization (changedMeaning k) t).value s) (ρ, z) =
      (eval (changedMeaning k) t ρ, z) :=
  compileCode_correct_of (changedMeaning k) (executeShift k) (changed_meaning_correct k) t s ρ z

theorem changed_indexed_model (k : Nat) (t : Term Prim Γ a) :
    (IndexedCode.ofTerm (changedMeaning k) t).toRealization =
      compileRealization (changedMeaning k) t := by
  apply SquareKit.ExecutableRealization.Realization.ext <;> rfl

example : run (executeShift 3)
    ((compileRealization (changedMeaning 3) (source 2)).value [.base])
    (((), 7), (99, ())) = (13, (99, ())) := by rfl

-- Maintenance change 2: a let-bound source, preserving the old call signature.
def oldClient (x : Nat) := (run execute (direct RealizationExamples.source []) (((), x), ())).1
def migratedClient (x : Nat) := (run execute (erased RealizationExamples.source []) (((), x), ())).1
theorem client_rollback : migratedClient = oldClient := rfl
theorem changed_source (x : Nat) : migratedClient x = x + 1 + x :=
  congrArg Prod.fst (RealizationExamples.selected_correct [] x ())

example : migratedClient 40 = 81 := changed_source 40
example : run execute (indexed (source 8) [.base]) (((), 7), (99, ())) =
    (15, (99, ())) := arbitrary_tail 8 7 [.base] (99, ())
end Stack

namespace Interval
open IntervalAnalysis CategoricalCompiler
open IntervalAnalysis.RealizationExamples
open SquareKit.RelationalRealization

@[noinline] def direct {Γ a} (t : Term HigherOrder.Prim Γ a) := (HigherOrder.compile t).impl
@[noinline] def erased {Γ a} (t : Term HigherOrder.Prim Γ a) := (selected t).value
@[noinline] def indexed {Γ a} (t : Term HigherOrder.Prim Γ a) :=
  (show Indexed (model t) from ⟨(HigherOrder.compile t).impl, rfl⟩).value
theorem erased_eq_direct {Γ a} (t : Term HigherOrder.Prim Γ a) :
    erased t = direct t := rfl
theorem indexed_eq_direct {Γ a} (t : Term HigherOrder.Prim Γ a) :
    indexed t = direct t := rfl

-- A reversible migration of the retained higher-order interval client.
def oldClient (C : IntervalAnalysis.Interval) := runDirect C
def migratedClient (C : IntervalAnalysis.Interval) := runSelected C
theorem client_rollback : migratedClient = oldClient := rfl
theorem migrated_contains {C I : IntervalAnalysis.Interval} {c x : ℚ}
    (hc : Contains C c) (hx : Contains I x) :
    Contains (migratedClient C I) ((x * x + c) * (x * x + c) + c) :=
  capturedTwice_contains hc hx

-- Primitive change is parameterized by an arbitrary represented shift.
def shift (K : IntervalAnalysis.Interval) := fun I => add I K
theorem shift_contains {K I : IntervalAnalysis.Interval} {k x : ℚ}
    (hk : Contains K k) (hx : Contains I x) : Contains (shift K I) (x + k) :=
  add_contains hx hk
def shifted (K : IntervalAnalysis.Interval) (k : ℚ) (hk : Contains K k) :
    Top representation representation :=
  ofMaps (shift K) (Erased.mk (fun x => x + k))
    (by intro r s h; simpa using shift_contains hk h)
theorem changed_primitive {K I : IntervalAnalysis.Interval} {k x : ℚ}
    (hk : Contains K k) (hx : Contains I x) :
    Contains ((shifted K k hk).value I) (x + k) := shift_contains hk hx

theorem changed_model_recovery (K : IntervalAnalysis.Interval) (k : ℚ)
    (hk : Contains K k) :
    (shifted K k hk).recover =
      (⟨shift K, (fun x => x + k), (fun h => shift_contains hk h)⟩ :
        Relational.RelSquare representation representation) := by
  simp [shifted, ofMaps, SquareKit.ExecutableRealization.Realization.recover]

-- The complete original source square is retained through a source change too.
theorem changed_source_recovery :
    (selected HigherOrder.fourthPower).recover =
      HigherOrder.compile HigherOrder.fourthPower :=
  (selected_recover _).trans (model_eq_original _)

-- Source change uses the same generic facade and the old theorem.
theorem changed_source {I : IntervalAnalysis.Interval} {x : ℚ} (hx : Contains I x) :
    Contains ((erased HigherOrder.fourthPower) () I) ((x*x)*(x*x)) :=
  HigherOrder.fourthPower_contains hx

@[noinline] def directChain : Nat → IntervalAnalysis.Interval → IntervalAnalysis.Interval
  | 0 => id
  | n + 1 => fun x => HigherOrder.increment (directChain n x)
def erasedChain : Nat → Top representation representation
  | 0 => identity representation
  | n + 1 => horizontal increment (erasedChain n)
noncomputable def chainModel : Nat → Relational.RelSquare representation representation
  | 0 => Relational.identity representation
  | n + 1 => Relational.compose increment.recover (chainModel n)
def indexedChain : (n : Nat) → Indexed (chainModel n)
  | 0 => ⟨id, rfl⟩
  | n + 1 => Indexed.horizontal indexedIncrement (indexedChain n)

theorem erased_chain_eq (n : Nat) : (erasedChain n).value = directChain n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (fun x => HigherOrder.increment ((erasedChain n).value x)) = _
    rw [ih]; rfl
theorem indexed_chain_eq (n : Nat) : (indexedChain n).value = directChain n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (fun x => HigherOrder.increment ((indexedChain n).value x)) = _
    rw [ih]; rfl
theorem chain_recovery (n : Nat) : (erasedChain n).recover = chainModel n := by
  induction n with
  | zero => simp [erasedChain, chainModel, identity,
      SquareKit.ExecutableRealization.Realization.recover]
  | succ n ih =>
    simp only [erasedChain, chainModel, horizontal,
      SquareKit.ExecutableRealization.Realization.recover, Erased.out_mk] at *
    rw [ih]

example : migratedClient ⟨1,2⟩ ⟨-1,2⟩ = ⟨-5,38⟩ := by
  change add (mul (add (mul ⟨-1, 2⟩ ⟨-1, 2⟩) ⟨1, 2⟩)
    (add (mul ⟨-1, 2⟩ ⟨-1, 2⟩) ⟨1, 2⟩)) ⟨1, 2⟩ = _
  norm_num [add, mul]
end Interval

namespace Selection
open Applications.Sorting.Head
open SquareKit.ExecutableRealization
abbrev Record := Int × Nat
def decode (r : Record) : Int := r.1 - 10
def key (expensive big : Bool) (x : Int) : Int :=
  let v := if expensive then (List.range 64).foldl (fun a _ => (a * 1664525 + 1013904223) % 2147483647) x else x
  v + if big then (2 : Int)^128 else 0
def input (n shape : Nat) : List Record :=
  (List.range n).map fun (i : Nat) =>
    (10 + (if shape == 0 then Int.ofNat i else if shape == 1 then Int.ofNat (n - i)
      else if shape == 2 then 7 else Int.ofNat ((i * 1103515245 + 12345) % 97)), i)

@[noinline] def erased (k : Int → Int) (xs : List Record) := run k decode xs
@[noinline] def directSort (k : Int → Int) (xs : List Record) :=
  ((sorting k decode).value xs).head?
@[noinline] def indexed (k : Int → Int) (xs : List Record) :=
  let s : Indexed (sortingModel k decode) := ⟨(sorting k decode).value, rfl⟩
  let h : Indexed (headModel decode) := ⟨List.head?, rfl⟩
  (Indexed.stagedHorizontal h s).value xs
@[noinline] def directSelect (k : Int → Int) (xs : List Record) := select k decode xs
@[noinline] def cached (k : Int → Int) (xs : List Record) := cachedSelect k decode xs
theorem cached_eq_direct (k : Int → Int) (xs : List Record) :
    cached k xs = directSort k xs := cachedSelect_eq_run k decode xs
@[noinline] def genericErased (k : Int → Int) (d : Record → Int) (xs : List Record) :=
  run k d xs
@[noinline] def genericSort (k : Int → Int) (d : Record → Int) (xs : List Record) :=
  ((sorting k d).value xs).head?
@[noinline] def genericIndexed (k : Int → Int) (d : Record → Int) (xs : List Record) :=
  let s : Indexed (sortingModel k d) := ⟨(sorting k d).value, rfl⟩
  let h : Indexed (headModel d) := ⟨List.head?, rfl⟩
  (Indexed.stagedHorizontal h s).value xs
@[noinline] def genericSelect (k : Int → Int) (d : Record → Int) (xs : List Record) :=
  select k d xs
@[noinline] def genericCached (k : Int → Int) (d : Record → Int) (xs : List Record) :=
  cachedSelect k d xs
theorem generic_contract (k : Int → Int) (d : Record → Int) (xs : List Record) :
    genericErased k d xs = genericSort k d xs ∧
    genericIndexed k d xs = genericSort k d xs ∧
    genericSelect k d xs = genericSort k d xs ∧
    genericCached k d xs = genericSort k d xs :=
  ⟨rfl, rfl, select_eq_run k d xs, cachedSelect_eq_run k d xs⟩
theorem erased_eq_direct (k : Int → Int) (xs : List Record) :
    erased k xs = directSort k xs := rfl
theorem indexed_eq_direct (k : Int → Int) (xs : List Record) :
    indexed k xs = directSort k xs := rfl
theorem select_eq_direct (k : Int → Int) (xs : List Record) :
    directSelect k xs = directSort k xs := select_eq_run k decode xs
example : directSelect id [(15,17), (15,99), (12,20)] = some (15,17) := by decide
example : indexed id [] = none := rfl
end Selection

namespace Bridge
open CategoricalCompiler Squares SquareKit
open Examples.ExecutableHigherOrder (base)

-- The old compiler is genuinely executable with this computable meaning.
def oldPrimitives : SquareCompiler.PrimitiveImpl base Arithmetic (@arithmeticMeaning) where
  impl := fun p => match p with
    | .lit n => fun _ => (n, false)
    | .add => fun p => (p.1.1 + p.2.1, !p.1.2)
    | .mul => fun p => (p.1.1 * p.2.1, p.2.2)
  correct := by
    intro a b p x
    cases p <;> rfl

theorem meaning_agrees {a b : Ty} (p : Arithmetic a b) (x : Val Nat a) :
    arithmeticMeaning p x = Examples.ExecutableHigherOrder.meaning p x := by
  cases p <;> simp [arithmeticMeaning, Examples.ExecutableHigherOrder.meaning,
    Examples.ExecutableHigherOrder.chosen_eq]

def primitiveBridge : RecursiveCarrierComparison.PrimitiveBridge oldPrimitives
  | _, _, .lit n => ⟨fun _ => (n, false), rfl⟩
  | _, _, .add => ⟨fun p => (p.1.1 + p.2.1, !p.1.2), rfl⟩
  | _, _, .mul => ⟨fun p => (p.1.1 * p.2.1, p.2.2), rfl⟩
def newPrimitives := RecursiveCarrierComparison.bridgePrimitives oldPrimitives primitiveBridge

@[noinline] def oldCapture (n : Nat) (tag : Bool) : FunctionRep base base :=
  (compile (SquareCompiler.target base oldPrimitives) lambdaExample).impl ((), (n,tag))
@[noinline] def newCapture (n : Nat) (tag : Bool) : ExecutableFunction.Function base base :=
  (ExecutableSquareCompiler.compileRealization base newPrimitives lambdaExample).value ((),(n,tag))
@[noinline] def oldTwice (f : FunctionRep base base) : FunctionRep base base :=
  ((compile (SquareCompiler.target base oldPrimitives)
    Examples.ExecutableHigherOrder.twice).impl ()).val.1 f
@[noinline] def newTwice (f : ExecutableFunction.Function base base) :
    ExecutableFunction.Function base base :=
  ((ExecutableSquareCompiler.compileRealization base newPrimitives
    Examples.ExecutableHigherOrder.twice).value ()).impl f
@[noinline] def oldApply (f : FunctionRep base base) (x : Nat × Bool) := f.val.1 x
@[noinline] def newApply (f : ExecutableFunction.Function base base) (x : Nat × Bool) := f.impl x

theorem capture_full (n : Nat) (tag : Bool) :
    newCapture n tag = RecursiveCarrierComparison.forward base (.arr .base .base)
      (oldCapture n tag) :=
  RecursiveCarrierComparison.compile_forward oldPrimitives primitiveBridge lambdaExample ((),(n,tag))

theorem capture_exact (n x : Nat) (tag argTag : Bool) :
    newApply (newCapture n tag) (x,argTag) = oldApply (oldCapture n tag) (x,argTag) := by
  rw [capture_full]
  rfl
theorem capture_result (n x : Nat) (tag argTag : Bool) :
    oldApply (oldCapture n tag) (x,argTag) = (n+x, !tag) := rfl
theorem twice_result (n x : Nat) (tag argTag : Bool) :
    newApply (newTwice (newCapture n tag)) (x,argTag) = (n+(n+x), !tag) := rfl

example : newApply (newTwice (newCapture 7 false)) (5,true) = (19,true) := twice_result 7 5 false true
example : oldApply (oldCapture 7 true) (5,false) = (12,false) := capture_result 7 5 true false
end Bridge
end RealizationCosts
