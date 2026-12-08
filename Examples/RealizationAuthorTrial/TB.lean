import Examples.ExecutableUnivalence

/-! Baseline caller for measured representation transport. Equivalence is a
hypothesis of this family, not a requirement on arbitrary relational decoders. -/
set_option autoImplicit false
set_option warningAsError true

namespace RealizationAuthorTrial.TB
open Representations.ExecutableTransport
open Resources
universe u

section Composition
variable {S T U : Type u} {e : S ≃ T} {d : T ≃ U}

/-- Retain the complete supplied composite, including both measured maps. -/
def composed (a : Adapter e) (b : Adapter d) : Adapter (e.trans d) :=
  a.trans b

theorem composed_full (a : Adapter e) (b : Adapter d) :
    composed a b = a.trans b := rfl

theorem composed_forward_value (a : Adapter e) (b : Adapter d) (s : S) :
    ((composed a b).forward s).1 = (e.trans d) s :=
  (composed a b).forward_value s

theorem composed_backward_value (a : Adapter e) (b : Adapter d) (t : U) :
    ((composed a b).backward t).1 = (e.trans d).symm t :=
  (composed a b).backward_value t

theorem backward_forward (a : Adapter e) (b : Adapter d) (s : S) :
    ((composed a b).backward ((composed a b).forward s).1).1 = s := by
  rw [composed_backward_value, composed_forward_value]
  exact (e.trans d).symm_apply_apply s

theorem forward_backward (a : Adapter e) (b : Adapter d) (t : U) :
    ((composed a b).forward ((composed a b).backward t).1).1 = t := by
  rw [composed_forward_value, composed_backward_value]
  exact (e.trans d).apply_symm_apply t

theorem composed_forward_bill (a : Adapter e) (b : Adapter d) (s : S) :
    ((composed a b).forward s).2 =
      (a.forward s).2 + (b.forward (a.forward s).1).2 := rfl

theorem composed_backward_bill (a : Adapter e) (b : Adapter d) (t : U) :
    ((composed a b).backward t).2 =
      (b.backward t).2 + (a.backward (b.backward t).1).2 := rfl

end Composition

section Native
variable {S T U : Type} {e : S ≃ T} {d : T ≃ U}

theorem composed_forward_native (a : Adapter e) (b : Adapter d) (s : S) :
    Examples.CubicalUnivalenceTransport.constantSection ((composed a b).forward s).1 =
      Examples.CubicalNativeUnivalenceTransport.observedNative (e.trans d) s :=
  Examples.ExecutableUnivalence.forward_native (composed a b) s

theorem composed_backward_native (a : Adapter e) (b : Adapter d) (t : U) :
    Examples.CubicalUnivalenceTransport.constantSection ((composed a b).backward t).1 =
      Examples.CompositionalUnivalence.observedInverse (e.trans d) t :=
  Examples.ExecutableUnivalence.backward_native (composed a b) t

theorem composed_concat_native (a : Adapter e) (b : Adapter d) (s : S) :
    Examples.CubicalUnivalenceTransport.constantSection ((composed a b).forward s).1 =
      Examples.CompositionalUnivalence.observedConcat e d s :=
  Examples.ExecutableUnivalence.composition_native a b s

end Native

def swap : (Nat × Bool) ≃ (Bool × Nat) where
  toFun x := (x.2, x.1)
  invFun x := (x.2, x.1)
  left_inv _ := rfl
  right_inv _ := rfl

def flipSwap : (Bool × Nat) ≃ (Nat × Bool) where
  toFun x := (x.2, !x.1)
  invFun x := (!x.2, x.1)
  left_inv x := by cases x with | mk b n => cases b <;> rfl
  right_inv x := by cases x with | mk n b => cases b <;> rfl

def swapAdapter : Adapter swap where
  forward x := ((x.2, x.1), 1)
  backward x := ((x.2, x.1), 1)
  forward_value _ := rfl
  backward_value _ := rfl

def flipSwapAdapter : Adapter flipSwap where
  forward x := ((x.2, !x.1), 1)
  backward x := ((!x.2, x.1), 1)
  forward_value _ := rfl
  backward_value _ := rfl

def concrete : Adapter (swap.trans flipSwap) := composed swapAdapter flipSwapAdapter

/-- Only the semantic presentation is chosen; executable maps remain supplied. -/
noncomputable def chosenSwap : (Nat × Bool) ≃ (Bool × Nat) :=
  Classical.choose (show ∃ e : (Nat × Bool) ≃ (Bool × Nat), e = swap from ⟨swap, rfl⟩)

theorem chosenSwap_eq : chosenSwap = swap :=
  Classical.choose_spec (show ∃ e : (Nat × Bool) ≃ (Bool × Nat), e = swap from ⟨swap, rfl⟩)

def chosenSwapAdapter : Adapter chosenSwap where
  forward x := ((x.2, x.1), 1)
  backward x := ((x.2, x.1), 1)
  forward_value x := by rw [chosenSwap_eq]; rfl
  backward_value x := by rw [chosenSwap_eq]; rfl

theorem chosen_composite_forward (x : Nat × Bool) :
    (composed chosenSwapAdapter flipSwapAdapter).forward x = concrete.forward x := rfl

/-- Reduce the supplied direct maps before compiling the chosen presentation. -/
def chosenComposite : Adapter (chosenSwap.trans flipSwap) where
  forward := concrete.forward
  backward := concrete.backward
  forward_value := (composed chosenSwapAdapter flipSwapAdapter).forward_value
  backward_value := (composed chosenSwapAdapter flipSwapAdapter).backward_value

theorem chosenComposite_full :
    chosenComposite = composed chosenSwapAdapter flipSwapAdapter := rfl

theorem concrete_forward (x : Nat × Bool) :
    concrete.forward x = ((x.1, !x.2), 2) := rfl

theorem concrete_backward (x : Nat × Bool) :
    concrete.backward x = ((x.1, !x.2), 2) := rfl

theorem concrete_round_trip (x : Nat × Bool) :
    (concrete.backward (concrete.forward x).1).1 = x :=
  backward_forward swapAdapter flipSwapAdapter x

theorem concrete_forward_bill (x : Nat × Bool) : (concrete.forward x).2 = 2 :=
  composed_forward_bill swapAdapter flipSwapAdapter x

theorem concrete_backward_bill (x : Nat × Bool) : (concrete.backward x).2 = 2 :=
  composed_backward_bill swapAdapter flipSwapAdapter x

example : concrete.forward (0, false) = ((0, true), 2) := concrete_forward _
example : concrete.forward (7, true) = ((7, false), 2) := concrete_forward _

/-- Independent calls; list allocation and setup have no tariff in this model. -/
def calls {S T : Type u} (f : S → Measured T Nat) : List S → Measured (List T) Nat
  | [] => ([], 0)
  | x :: xs => Resources.bind (f x) fun y =>
      Resources.bind (calls f xs) fun ys => (y :: ys, 0)

theorem calls_nil {S T : Type u} (f : S → Measured T Nat) :
    calls f [] = ([], 0) := rfl

theorem calls_bill {S T : Type u} (f : S → Measured T Nat) (xs : List S) :
    (calls f xs).2 = (xs.map (fun x => (f x).2)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [calls, Resources.bind, ih]

def costedIdentity (bill : Nat) : Adapter (Equiv.refl Nat) where
  forward n := (n, bill)
  backward n := (n, bill)
  forward_value _ := rfl
  backward_value _ := rfl

theorem equal_values_different_bills (n : Nat) :
    ((costedIdentity 0).forward n).1 = ((costedIdentity 1).forward n).1 ∧
    ((costedIdentity 0).forward n).2 ≠ ((costedIdentity 1).forward n).2 :=
  ⟨rfl, Nat.zero_ne_one⟩

/-- A genuinely input-dependent tariff exercises the intermediate call values. -/
def varyingSwap : Adapter swap where
  forward x := ((x.2, x.1), x.1 + 1)
  backward x := ((x.2, x.1), x.2 + 2)
  forward_value _ := rfl
  backward_value _ := rfl

def varyingFlip : Adapter flipSwap where
  forward x := ((x.2, !x.1), if x.1 then x.2 + 3 else x.2 + 5)
  backward x := ((!x.2, x.1), if x.2 then x.1 + 7 else x.1 + 11)
  forward_value _ := rfl
  backward_value _ := rfl

example : ((composed varyingSwap varyingFlip).forward (7, true)).2 = 18 :=
  composed_forward_bill varyingSwap varyingFlip _

example : ((composed varyingSwap varyingFlip).backward (7, false)).2 = 27 :=
  composed_backward_bill varyingSwap varyingFlip _

section Cancellation
variable {S T U : Type u} {e : S ≃ T} {d : T ≃ U}

/-- Reuse the complete first composite and reverse it without erasing bills. -/
def cancelled (a : Adapter e) (b : Adapter d) :
    Adapter ((e.trans d).trans (e.trans d).symm) :=
  composed (composed a b) (composed a b).symm

theorem cancelled_full (a : Adapter e) (b : Adapter d) :
    cancelled a b = (a.trans b).trans (a.trans b).symm := rfl

theorem cancelled_forward_value (a : Adapter e) (b : Adapter d) (s : S) :
    ((cancelled a b).forward s).1 = s :=
  backward_forward a b s

theorem cancelled_backward_value (a : Adapter e) (b : Adapter d) (s : S) :
    ((cancelled a b).backward s).1 = s :=
  backward_forward a b s

theorem cancelled_forward_bill (a : Adapter e) (b : Adapter d) (s : S) :
    ((cancelled a b).forward s).2 =
      ((composed a b).forward s).2 +
        ((composed a b).backward ((composed a b).forward s).1).2 :=
  composed_forward_bill (composed a b) (composed a b).symm s

theorem cancelled_backward_bill (a : Adapter e) (b : Adapter d) (s : S) :
    ((cancelled a b).backward s).2 =
      ((composed a b).forward s).2 +
        ((composed a b).backward ((composed a b).forward s).1).2 :=
  composed_backward_bill (composed a b) (composed a b).symm s

theorem cancelled_expanded_bill (a : Adapter e) (b : Adapter d) (s : S) :
    ((cancelled a b).forward s).2 =
      ((a.forward s).2 + (b.forward (a.forward s).1).2) +
        ((b.backward (b.forward (a.forward s).1).1).2 +
          (a.backward (b.backward (b.forward (a.forward s).1).1).1).2) := rfl

theorem cancelled_positive (a : Adapter e) (b : Adapter d) (s : S)
    (h : 0 < ((composed a b).forward s).2) :
    0 < ((cancelled a b).forward s).2 := by
  rw [cancelled_forward_bill]
  omega

end Cancellation

def concreteCancellation := cancelled swapAdapter flipSwapAdapter

theorem concrete_cancellation_forward (x : Nat × Bool) :
    concreteCancellation.forward x = (x, 4) := by
  apply Prod.ext
  · exact cancelled_forward_value swapAdapter flipSwapAdapter x
  · exact cancelled_forward_bill swapAdapter flipSwapAdapter x

theorem concrete_cancellation_backward (x : Nat × Bool) :
    concreteCancellation.backward x = (x, 4) := by
  apply Prod.ext
  · exact cancelled_backward_value swapAdapter flipSwapAdapter x
  · exact cancelled_backward_bill swapAdapter flipSwapAdapter x

theorem concrete_cancellation_positive (x : Nat × Bool) :
    0 < (concreteCancellation.forward x).2 :=
  cancelled_positive swapAdapter flipSwapAdapter x (by change 0 < 2; decide)

theorem cancellation_not_zero_cost (x : Nat × Bool) :
    concreteCancellation.forward x ≠ (x, 0) := by
  rw [concrete_cancellation_forward]
  intro h
  have impossible := congrArg Prod.snd h
  cases impossible

def runtimeTests : IO Unit := do
  for x in [(0, false), (7, true)] do
    let expected := (x.1, !x.2)
    unless concrete.forward x == (expected, 2) do
      throw (IO.userError "forward value/bill mismatch")
    unless concrete.backward expected == (x, 2) do
      throw (IO.userError "backward value/bill mismatch")
    unless chosenComposite.forward x == (expected, 2) do
      throw (IO.userError "chosen semantic presentation mismatch")
    IO.println s!"forward {repr x} -> {repr (concrete.forward x)}; backward -> {repr (concrete.backward expected)}"
  unless calls concrete.forward [] == ([], 0) do
    throw (IO.userError "empty calls charged")
  unless calls concrete.forward [(0, false), (7, true)] == ([(0, true), (7, false)], 4) do
    throw (IO.userError "list bill mismatch")
  unless ((composed varyingSwap varyingFlip).forward (7, true)).2 == 18 do
    throw (IO.userError "input-dependent forward bill mismatch")
  unless ((composed varyingSwap varyingFlip).backward (7, false)).2 == 27 do
    throw (IO.userError "input-dependent backward bill mismatch")
  IO.println "T-B first-use checks passed."

def reuseTests : IO Unit := do
  for x in [(0, false), (7, true)] do
    unless concreteCancellation.forward x == (x, 4) do
      throw (IO.userError "forward cancellation lost value or bill")
    unless concreteCancellation.backward x == (x, 4) do
      throw (IO.userError "backward cancellation lost value or bill")
    IO.println s!"cancel {repr x} -> {repr (concreteCancellation.forward x)}"
  unless calls concreteCancellation.forward [] == ([], 0) do
    throw (IO.userError "empty cancellation list charged")
  unless calls concreteCancellation.forward [(0, false), (7, true)] ==
      ([(0, false), (7, true)], 8) do
    throw (IO.userError "cancellation list value/bill mismatch")
  IO.println "T-B reuse checks passed."

end RealizationAuthorTrial.TB
