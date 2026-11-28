import Examples.MapDeletion
import Applications.Search.OrderedMap.Modify

/-!
# Modify clients and separating state models

Recovered from donor `20a5b5537a704be016d09e4eb31db0dad8a12d61`,
`Examples/MapModify.lean`. Counters below are hidden metadata, not callback counts.
-/
set_option autoImplicit false
set_option warningAsError true

namespace Examples.MapModify
open Search.OrderedMap

abbrev State := Counted.State (Fin 2) Bool
def start : State := (fun key => if key = 1 then some true else none, 0)
def ops : ModifyOps (Fin 2) Bool State := Counted.ops.toModifyOps

theorem laws : ModifyLaws ops Counted.Valid := Counted.laws.toModifyOps_laws
theorem start_valid : Counted.Valid start := ⟨0, rfl⟩

def created := ops.modify 0 (fun _ => some false) start
def kept := ops.modify 0 id created
def overwritten := ops.modify 0 (Option.map Bool.not) kept
def deleted := ops.modify 0 (fun _ => none) overwritten

theorem stages_valid :
    Counted.Valid created ∧ Counted.Valid kept ∧
      Counted.Valid overwritten ∧ Counted.Valid deleted := by
  have hc := laws.modify_valid 0 (fun _ => some false) start start_valid
  have hk := laws.modify_valid 0 id created hc
  have ho := laws.modify_valid 0 (Option.map Bool.not) kept hk
  exact ⟨hc, hk, ho, laws.modify_valid 0 (fun _ => none) overwritten ho⟩

theorem stage_queries :
    ops.lookup 0 start = none ∧ ops.lookup 0 created = some false ∧
    ops.lookup 0 kept = some false ∧ ops.lookup 0 overwritten = some true ∧
    ops.lookup 0 deleted = none ∧ ops.lookup 1 deleted = some true := by decide

theorem stage_counters :
    created.2 = 2 ∧ kept.2 = 4 ∧ overwritten.2 = 6 ∧ deleted.2 = 8 := by decide

theorem identity_observation :
    (fun key => ops.lookup key kept) = fun key => ops.lookup key created := by
  rw [show kept = ops.modify 0 id created from rfl,
    laws.lookup_modify 0 id stages_valid.1]
  exact Function.update_eq_self _ _

theorem identity_changes_state : kept ≠ created := by
  intro h
  have := congrArg Prod.snd h
  change 4 = 2 at this
  contradiction

def oddStart : State := (start.1, 1)

theorem odd_invalid : ¬ Counted.Valid oddStart := Nat.not_even_one

/-- Both mutation branches consume the unconditional whole-record theorem. -/
theorem raw_round_trip :
    Counted.ops.toModifyOps.toDeleteOps.bind 0 false oddStart =
      Counted.ops.bind 0 false oddStart ∧
    Counted.ops.toModifyOps.toDeleteOps.delete 0 oddStart =
      Counted.ops.delete 0 oddStart := by
  rw [DeleteOps.toDeleteOps_toModifyOps]
  exact ⟨rfl, rfl⟩

theorem odd_results :
    (Counted.ops.bind 0 false oddStart).2 = 3 ∧
    (Counted.ops.delete 0 oddStart).2 = 3 := by decide

def alistModified :=
  (deleteAlists Nat Bool).toModifyOps.modify 0 (Option.map Bool.not) MapDeletion.second

theorem alist_modified_entries :
    alistModified.entries = [⟨0, true⟩, ⟨1, true⟩, ⟨2, true⟩] := by decide

theorem alist_modified_query :
    (deleteAlists Nat Bool).lookup 0 alistModified = some true := by
  have h := (delete_alists_valid.toModifyOps_laws.modify_lookup
    0 (Option.map Bool.not) MapDeletion.second True.intro).1
  exact h.trans (by decide)

/-- This implementation can inspect the callback away from the current value. -/
def counterDelta (f : Option Bool → Option Bool) : Nat :=
  if f none = none then 1 else 2

def historyOps : ModifyOps (Fin 2) Bool State where
  empty := (fun _ => none, 0)
  modify key f m := (Function.update m.1 key (f (m.1 key)), m.2 + counterDelta f)
  lookup key m := m.1 key

theorem history_laws : ModifyLaws historyOps (fun _ => True) where
  empty_lookup _ := rfl
  empty_valid := True.intro
  modify_lookup key f m _ := by
    constructor
    · simp [historyOps]
    · intro query hq
      simp [historyOps, hq]
  modify_valid _ _ _ _ := True.intro

def historyStart : State := (fun key => if key = 0 then some false else some true, 0)
def historyOriginal := historyOps.modify 0 id historyStart
def historyRebuilt := historyOps.toDeleteOps.toModifyOps.modify 0 id historyStart

theorem history_round_trip_lookup :
    (fun key => historyOps.lookup key historyRebuilt) =
      fun key => historyOps.lookup key historyOriginal :=
  history_laws.round_trip_lookup 0 id True.intro

theorem history_outputs_valid :
    (fun _ : State => True) historyOriginal ∧ (fun _ : State => True) historyRebuilt :=
  ⟨history_laws.modify_valid 0 id historyStart True.intro,
    history_laws.round_trip_valid 0 id (m := historyStart) True.intro⟩

theorem history_counters : historyOriginal.2 = 1 ∧ historyRebuilt.2 = 2 := by decide

theorem history_round_trip_states_ne : historyRebuilt ≠ historyOriginal := by
  intro h
  have := congrArg Prod.snd h
  change 2 = 1 at this
  contradiction

theorem empty_payload_modify (m : Counted.State Nat Empty) (hm : Counted.Valid m)
    (f : Option Empty → Option Empty) :
    Counted.Valid (Counted.ops.toModifyOps.modify 0 f m) ∧
    (Counted.ops.toModifyOps.modify 0 f m).1 = m.1 ∧
    (Counted.ops.toModifyOps.modify 0 f m).2 = m.2 + 2 := by
  have result : f (m.1 0) = none := by
    cases h : f (m.1 0) with
    | none => rfl
    | some x => exact x.elim
  have eqn : Counted.ops.toModifyOps.modify 0 f m = Counted.ops.delete 0 m := by
    simp only [DeleteOps.toModifyOps, Counted.ops, result]
  rw [eqn]
  exact MapDeletion.empty_payload_delete m hm

theorem stored_none_created :
    (deleteAlists Nat (Option Bool)).toModifyOps.lookup 0
      ((deleteAlists Nat (Option Bool)).toModifyOps.modify 0 (fun _ => some none) ∅) =
      some none :=
  ((delete_alists_valid (κ := Nat) (ν := Option Bool)).toModifyOps_laws.modify_lookup
    0 (fun _ => some none) ∅ True.intro).1

universe u v w
theorem no_empty_carrier {κ : Type u} {ν : Type v} :
    ¬ Nonempty (ModifyOps κ ν Empty) :=
  fun ⟨ops⟩ => ops.empty.elim

theorem empty_key_initialized :
    Counted.Valid
      ((Counted.ops : DeleteOps Empty Bool (Counted.State Empty Bool)).toModifyOps.empty) :=
  Counted.laws.toModifyOps_laws.empty_valid

theorem independent_universes
    (raw : DeleteOps (ULift.{u} Nat) (ULift.{v} Bool) (ULift.{w} (Nat → Option Bool))) :
    raw.toModifyOps.toDeleteOps = raw :=
  raw.toDeleteOps_toModifyOps

end Examples.MapModify
