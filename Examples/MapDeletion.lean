import Applications.Search.OrderedMap.DeletionModels
import Applications.Search.OrderedMap.DeletionClient
import Mathlib.Data.Set.Finite.Basic

/-! Checked clients of optional map deletion. -/
set_option autoImplicit false
set_option warningAsError true

namespace Examples.MapDeletion
open Search.OrderedMap

/-- A genuinely absent deletion retains a seeded, unrelated key. -/
theorem absent_alist_lookup :
    (deleteAlists Nat Bool).lookup 2
      ((deleteAlists Nat Bool).delete 0 (AList.singleton 2 true)) = some true := by
  rw [delete_alists_laws.lookup_delete]
  decide

/-- Stored optional payloads are not absence. -/
theorem stored_none_delete :
    (deleteAlists Nat (Option Bool)).lookup 0
      ((deleteAlists Nat (Option Bool)).bind 0 none ∅) = some none ∧
    (deleteAlists Nat (Option Bool)).lookup 0
      ((deleteAlists Nat (Option Bool)).delete 0
        ((deleteAlists Nat (Option Bool)).bind 0 none ∅)) = none := by
  constructor
  · change AList.lookup 0 (AList.insert 0 (none : Option Bool) (∅ : AList (fun _ : Nat => Option Bool))) = _
    exact AList.lookup_insert _
  · exact ((delete_alists_valid (κ := Nat) (ν := Option Bool)).delete_lookup 0 _ True.intro).1

/-- Arbitrary ALists compare with their complete function observations. -/
theorem alist_client_function {κ ν : Type} [DecidableEq κ]
    (a b : κ) (x y : ν) (m : AList (fun _ : κ => ν)) :
    alistObserve (deleteClient (deleteAlists κ ν) a x b y m) =
      deleteClient (deleteFunctions κ ν) a x b y (alistObserve m) :=
  delete_alists_valid.client_observation_agrees delete_functions_valid
    a x b y True.intro True.intro rfl

def seeded : AList (fun _ : Nat => Bool) := AList.singleton 2 true
def first := (deleteAlists Nat Bool).bind 0 false seeded
def second := (deleteAlists Nat Bool).bind 1 true first
def finalMap := deleteClient (deleteAlists Nat Bool) 0 false 1 true seeded

theorem actual_entries :
    first.entries = [⟨0, false⟩, ⟨2, true⟩] ∧
    second.entries = [⟨1, true⟩, ⟨0, false⟩, ⟨2, true⟩] ∧
    finalMap.entries = [⟨1, true⟩, ⟨2, true⟩] := by decide

theorem third_key_retained :
    (deleteAlists Nat Bool).lookup 2 finalMap = some true := by
  exact (delete_alists_valid (κ := Nat) (ν := Bool)).client_lookup_untouched
    0 false 1 true True.intro 2 (by decide) (by decide)

theorem same_key_deleted (m : AList (fun _ : Nat => Bool)) :
    (deleteAlists Nat Bool).lookup 0
      (deleteClient (deleteAlists Nat Bool) 0 false 0 true m) = none :=
  delete_alists_valid.client_lookup_same 0 false true True.intro

/-- No finite-support restriction is hidden in the arbitrary-start theorem. -/
theorem infinite_start :
    deleteClient (deleteFunctions Nat Bool) 0 false 1 false (fun _ => some true) 2 =
      some true :=
  (delete_functions_valid (κ := Nat) (ν := Bool)).client_lookup_untouched
    0 false 1 false (m := fun _ => some true) True.intro 2 (by decide) (by decide)

universe u v w

theorem counted_client {κ : Type u} {ν : Type v} [DecidableEq κ]
    (m : Counted.State κ ν) (hm : Counted.Valid m) (a b : κ) (x y : ν) :
    Counted.Valid (Counted.ops.bind a x m) ∧
    Counted.Valid (Counted.ops.bind b y (Counted.ops.bind a x m)) ∧
    Counted.Valid (deleteClient Counted.ops a x b y m) ∧
    (deleteClient Counted.ops a x b y m).1 =
      deleteClient (deleteFunctions κ ν) a x b y m.1 := by
  have states := Counted.laws.client_intermediate_valid a x b y hm
  exact ⟨states.1, states.2.1, states.2.2,
    Counted.laws.client_observation_agrees delete_functions_valid
      a x b y hm True.intro rfl⟩

def countedFinal : Counted.State Nat Bool :=
  deleteClient Counted.ops 0 false 1 true Counted.ops.empty

theorem counted_final_valid : Counted.Valid countedFinal :=
  (Counted.laws.client_intermediate_valid 0 false 1 true Counted.laws.empty_valid).2.2

theorem absent_after_client :
    Counted.ops.lookup 0 countedFinal = none ∧
    Counted.Valid (Counted.ops.delete 0 countedFinal) ∧
    (Counted.ops.delete 0 countedFinal).1 = countedFinal.1 ∧
    (Counted.ops.delete 0 countedFinal).2 = 8 ∧
    Counted.ops.delete 0 countedFinal ≠ countedFinal := by
  have absent : Counted.ops.lookup 0 countedFinal = none :=
    Counted.laws.client_lookup_deleted 0 false 1 true Counted.laws.empty_valid
  refine ⟨absent, Counted.laws.delete_valid 0 _ counted_final_valid,
    Counted.laws.delete_absent 0 counted_final_valid absent, rfl, ?_⟩
  intro h
  have := congrArg Prod.snd h
  change 8 = 6 at this
  contradiction

/-- Initialization exists without keys; payload emptiness still allows deletion. -/
theorem empty_key_initialized :
    Counted.Valid (Counted.ops.empty : Counted.State Empty Bool) :=
  Counted.laws.empty_valid

theorem empty_payload_delete (m : Counted.State Nat Empty) (hm : Counted.Valid m) :
    Counted.Valid (Counted.ops.delete 0 m) ∧
    (Counted.ops.delete 0 m).1 = m.1 ∧ (Counted.ops.delete 0 m).2 = m.2 + 2 := by
  have absent : Counted.ops.lookup 0 m = none := by
    cases h : m.1 0 with
    | none => exact h
    | some x => exact x.elim
  exact ⟨Counted.laws.delete_valid 0 m hm, Counted.laws.delete_absent 0 hm absent, rfl⟩

theorem no_empty_carrier {κ : Type u} {ν : Type v} :
    ¬ Nonempty (DeleteOps κ ν Empty) :=
  fun ⟨ops⟩ => ops.empty.elim

/-- The bridge feeds the existing Square client with the same raw computations. -/
theorem restricted_square (m : Counted.State Nat Bool) (hm : Counted.Valid m)
    (bindings : List (Nat × Bool)) :
    (bindAll (Counted.ops.toOps.restrict Counted.Valid Counted.laws.empty_valid
      Counted.laws.bind_valid) bindings ⟨m, hm⟩).1.1 = writeAll bindings m.1 :=
  ((Counted.laws.restrict Prod.fst (fun _ _ _ => rfl)).toLaws.bindAllSquare bindings).commutes
    ⟨m, hm⟩

/-- Key, payload and carrier levels can differ even through the subtype bridge. -/
theorem independent_universes
    (ops : DeleteOps (ULift.{u} Nat) (ULift.{v} Bool) (ULift.{w} (Nat → Option Bool)))
    (Valid : ULift.{w} (Nat → Option Bool) → Prop) (h : ValidDeleteLaws ops Valid) :
    DeleteLaws (ops.restrict Valid h.empty_valid h.bind_valid h.delete_valid)
      (fun m key => ops.lookup key m.1) :=
  h.restrict _ (fun _ _ _ => rfl)

/-- Finite ALists cannot represent every unrestricted partial function. -/
theorem alist_lookup_not_surjective :
    ¬ Function.Surjective (alistObserve (κ := Nat) (ν := Bool)) := by
  intro h
  obtain ⟨s, hs⟩ := h (fun _ => some false)
  obtain ⟨key, hk⟩ := Finset.exists_notMem s.keys.toFinset
  have hnot : key ∉ s := by
    intro hmem
    exact hk (List.mem_toFinset.mpr (AList.mem_keys.mp hmem))
  have hn : AList.lookup key s = none := AList.lookup_eq_none.mpr hnot
  have hv : AList.lookup key s = some false := congrFun hs key
  have bad : (none : Option Bool) = some false := hn.symm.trans hv
  cases bad

theorem empty_key_lookup {ν : Type v} (m : Empty → Option ν) :
    m = fun _ => none := by
  funext key
  exact key.elim

theorem empty_payload_lookup {κ : Type u} (m : κ → Option Empty) (key : κ) :
    m key = none := by
  cases m key with
  | none => rfl
  | some value => exact value.elim

/-- A Boolean truth-set observation would lose a present false payload. -/
theorem truth_observation_forgets_false :
    let absent : Meaning Nat Bool := fun _ => none
    let present := (deleteFunctions Nat Bool).bind 0 false absent
    present 0 ≠ absent 0 ∧
      (fun key => present key = some true) = (fun key => absent key = some true) := by
  dsimp
  refine ⟨by decide, ?_⟩
  funext key
  by_cases h : key = 0 <;> simp [deleteFunctions, functions, write, h]

end Examples.MapDeletion
