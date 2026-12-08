import SquareKit.ExecutableRealization
import Examples.ExecutableUnivalence

/-! Transport-family realization selecting both measured directions.
Equivalence assumptions belong to this family, not arbitrary decoder or
relational families. Bills count supplied primitive calls, not machine time. -/
set_option autoImplicit false
set_option warningAsError true

namespace RealizationAuthorTrial.TC
open Representations.ExecutableTransport Resources
open SquareKit.ExecutableRealization

universe u
variable {S T U : Type u}

def observe {e : S ≃ T} (a : Adapter e) :
    (S → Measured T Nat) × (T → Measured S Nat) :=
  (a.forward, a.backward)

abbrev Transport (e : S ≃ T) := Realization (@observe S T e)

@[macro_inline] def retainAdapter {e : S ≃ T} (a : Adapter e) : Transport e where
  model := Erased.mk a
  value := (a.forward, a.backward)
  correct := by simp [observe]

theorem recover_retainAdapter {e : S ≃ T} (a : Adapter e) :
    (retainAdapter a).recover = a := Erased.out_mk a

@[macro_inline] def compose {e : S ≃ T} {d : T ≃ U}
    (a : Adapter e) (b : Adapter d) : Transport (e.trans d) where
  model := Erased.mk (a.trans b)
  value := (fun s => Resources.bind (a.forward s) b.forward,
    fun t => Resources.bind (b.backward t) a.backward)
  correct := by simp [observe, Adapter.trans]

theorem recover_compose {e : S ≃ T} {d : T ≃ U}
    (a : Adapter e) (b : Adapter d) :
    (compose a b).recover = a.trans b := Erased.out_mk _

theorem compose_forward {e : S ≃ T} {d : T ≃ U}
    (a : Adapter e) (b : Adapter d) (s : S) :
    ((compose a b).value.1 s).1 = (e.trans d) s :=
  (a.trans b).forward_value s

theorem compose_backward {e : S ≃ T} {d : T ≃ U}
    (a : Adapter e) (b : Adapter d) (t : U) :
    ((compose a b).value.2 t).1 = (e.trans d).symm t :=
  (a.trans b).backward_value t

theorem compose_backward_forward {e : S ≃ T} {d : T ≃ U}
    (a : Adapter e) (b : Adapter d) (s : S) :
    ((compose a b).value.2 ((compose a b).value.1 s).1).1 = s := by
  rw [compose_backward, compose_forward]
  exact (e.trans d).symm_apply_apply s

theorem compose_forward_backward {e : S ≃ T} {d : T ≃ U}
    (a : Adapter e) (b : Adapter d) (t : U) :
    ((compose a b).value.1 ((compose a b).value.2 t).1).1 = t := by
  rw [compose_forward, compose_backward]
  exact (e.trans d).apply_symm_apply t

theorem compose_forward_bill {e : S ≃ T} {d : T ≃ U}
    (a : Adapter e) (b : Adapter d) (s : S) :
    ((compose a b).value.1 s).2 =
      (a.forward s).2 + (b.forward (a.forward s).1).2 := rfl

theorem compose_backward_bill {e : S ≃ T} {d : T ≃ U}
    (a : Adapter e) (b : Adapter d) (t : U) :
    ((compose a b).value.2 t).2 =
      (b.backward t).2 + (a.backward (b.backward t).1).2 := rfl

theorem compose_forward_native {S T U : Type} {e : S ≃ T} {d : T ≃ U}
    (a : Adapter e) (b : Adapter d) (s : S) :
    Examples.CubicalUnivalenceTransport.constantSection ((compose a b).value.1 s).1 =
      Examples.CubicalNativeUnivalenceTransport.observedNative (e.trans d) s :=
  Examples.ExecutableUnivalence.forward_native (a.trans b) s

theorem compose_backward_native {S T U : Type} {e : S ≃ T} {d : T ≃ U}
    (a : Adapter e) (b : Adapter d) (t : U) :
    Examples.CubicalUnivalenceTransport.constantSection ((compose a b).value.2 t).1 =
      Examples.CompositionalUnivalence.observedInverse (e.trans d) t :=
  Examples.ExecutableUnivalence.backward_native (a.trans b) t

theorem compose_concat_native {S T U : Type} {e : S ≃ T} {d : T ≃ U}
    (a : Adapter e) (b : Adapter d) (s : S) :
    Examples.CubicalUnivalenceTransport.constantSection ((compose a b).value.1 s).1 =
      Examples.CompositionalUnivalence.observedConcat e d s :=
  Examples.ExecutableUnivalence.composition_native a b s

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

def first : Adapter swap := primitive swap
def second : Adapter flipSwap := primitive flipSwap
def concrete := compose first second

theorem concrete_forward (x : Nat × Bool) :
    concrete.value.1 x = ((x.1, !x.2), 2) := rfl

theorem concrete_backward (x : Nat × Bool) :
    concrete.value.2 x = ((x.1, !x.2), 2) := rfl

theorem concrete_roundtrip (x : Nat × Bool) :
    (concrete.value.2 (concrete.value.1 x).1).1 = x :=
  compose_backward_forward first second x

noncomputable def semanticSwap : (Nat × Bool) ≃ (Bool × Nat) :=
  Classical.choose (show ∃ e : (Nat × Bool) ≃ (Bool × Nat), e = swap from ⟨swap, rfl⟩)

theorem semanticSwap_eq : semanticSwap = swap :=
  Classical.choose_spec (show ∃ e : (Nat × Bool) ≃ (Bool × Nat), e = swap from ⟨swap, rfl⟩)

def choiceFirst : Adapter semanticSwap where
  forward x := ((x.2, x.1), 1)
  backward x := ((x.2, x.1), 1)
  forward_value x := by rw [semanticSwap_eq]; rfl
  backward_value x := by rw [semanticSwap_eq]; rfl

def choiceConcrete := compose choiceFirst second

theorem choiceConcrete_forward (x : Nat × Bool) :
    choiceConcrete.value.1 x = concrete.value.1 x := rfl

def expensiveFirst : Adapter swap where
  forward x := ((x.2, x.1), 3)
  backward x := ((x.2, x.1), 3)
  forward_value _ := rfl
  backward_value _ := rfl

theorem values_do_not_determine_bills (x : Nat × Bool) :
    ((compose expensiveFirst second).value.1 x).1 = (concrete.value.1 x).1 ∧
    ((compose expensiveFirst second).value.1 x).2 ≠ (concrete.value.1 x).2 :=
  ⟨rfl, by change 4 ≠ 2; decide⟩

def calls {A B : Type u} (f : A → Measured B Nat) :
    List A → Measured (List B) Nat
  | [] => ([], 0)
  | x :: xs => Resources.bind (f x) fun y =>
      Resources.bind (calls f xs) fun ys => (y :: ys, 0)

theorem calls_nil {A B : Type u} (f : A → Measured B Nat) :
    calls f [] = ([], 0) := rfl

theorem calls_bill {A B : Type u} (f : A → Measured B Nat) (xs : List A) :
    (calls f xs).2 = (xs.map (fun x => (f x).2)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [calls, Resources.bind, ih]

theorem selected_forward {e : S ≃ T} (r : Transport e) (s : S) :
    (r.value.1 s).1 = e s := by
  rw [r.correct]
  exact r.recover.forward_value s

theorem selected_backward {e : S ≃ T} (r : Transport e) (t : T) :
    (r.value.2 t).1 = e.symm t := by
  rw [r.correct]
  exact r.recover.backward_value t

/-- Retain the actual adapter followed by its reversal, including every bill. -/
@[macro_inline] def cancel {e : S ≃ T} (r : Transport e) :
    Transport (e.trans e.symm) where
  model := Erased.mk (r.recover.trans r.recover.symm)
  value := (fun s => Resources.bind (r.value.1 s) r.value.2,
    fun s => Resources.bind (r.value.1 s) r.value.2)
  correct := by
    simp only [Erased.out_mk]
    rw [r.correct]
    rfl

theorem recover_cancel {e : S ≃ T} (r : Transport e) :
    (cancel r).recover = r.recover.trans r.recover.symm := Erased.out_mk _

theorem recover_cancel_composite {e : S ≃ T} {d : T ≃ U}
    (a : Adapter e) (b : Adapter d) :
    (cancel (compose a b)).recover = (a.trans b).trans (a.trans b).symm := by
  rw [recover_cancel, recover_compose]

theorem cancel_forward_value {e : S ≃ T} (r : Transport e) (s : S) :
    ((cancel r).value.1 s).1 = s := by
  change (r.value.2 (r.value.1 s).1).1 = s
  rw [selected_backward, selected_forward]
  exact e.symm_apply_apply s

theorem cancel_backward_value {e : S ≃ T} (r : Transport e) (s : S) :
    ((cancel r).value.2 s).1 = s :=
  cancel_forward_value r s

theorem cancel_forward_bill {e : S ≃ T} (r : Transport e) (s : S) :
    ((cancel r).value.1 s).2 =
      (r.value.1 s).2 + (r.value.2 (r.value.1 s).1).2 := rfl

theorem cancel_backward_bill {e : S ≃ T} (r : Transport e) (s : S) :
    ((cancel r).value.2 s).2 =
      (r.value.1 s).2 + (r.value.2 (r.value.1 s).1).2 := rfl

def cancellation := cancel concrete
def choiceCancellation := cancel choiceConcrete

theorem cancellation_forward (x : Nat × Bool) :
    cancellation.value.1 x = (x, 4) := by
  apply Prod.ext
  · exact cancel_forward_value concrete x
  · rfl

theorem cancellation_backward (x : Nat × Bool) :
    cancellation.value.2 x = (x, 4) := cancellation_forward x

theorem cancellation_not_free (x : Nat × Bool) :
    0 < (cancellation.value.1 x).2 := by
  rw [cancellation_forward]
  change 0 < 4
  decide

theorem cancellation_retains_complete_adapter :
    cancellation.recover = (first.trans second).trans (first.trans second).symm :=
  recover_cancel_composite first second

def runtimeTests : IO Unit := do
  for x in ([(0, false), (7, true)] : List (Nat × Bool)) do
    let y := concrete.value.1 x
    unless y == ((x.1, !x.2), 2) do
      throw (IO.userError "forward mismatch")
    unless concrete.value.2 y.1 == (x, 2) do
      throw (IO.userError "backward mismatch")
    unless choiceConcrete.value.1 x == y do
      throw (IO.userError "choice presentation mismatch")
    unless cancellation.value.1 x == (x, 4) &&
        cancellation.value.2 x == (x, 4) do
      throw (IO.userError "cancellation lost values or bills")
    unless choiceCancellation.value.1 x == (x, 4) do
      throw (IO.userError "choice cancellation mismatch")
    IO.println s!"forward {x} -> {y}; backward -> {concrete.value.2 y.1}"
    IO.println s!"cancellation {x} -> {cancellation.value.1 x}"
  unless calls concrete.value.1 [] == ([], 0) do
    throw (IO.userError "empty calls billed")
  unless calls cancellation.value.1 [] == ([], 0) do
    throw (IO.userError "empty cancellation calls billed")
  unless calls cancellation.value.1 [(0, false), (7, true)] ==
      ([(0, false), (7, true)], 8) do
    throw (IO.userError "cancellation list mismatch")

end RealizationAuthorTrial.TC
