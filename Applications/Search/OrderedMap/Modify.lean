import Applications.Search.OrderedMap.DeletionInvariant
import Mathlib.Logic.Function.Basic

/-!
# Optional-value modification and map round trips

FDSA Exercise 6.2, through `Applications/Collections/Modify.lean` at donor
`20a5b5537a704be016d09e4eb31db0dad8a12d61`. The source notice is retained in
`DeletionInvariant.lean`. These contracts describe lookup and validity, not
callback counts. Reverse reconstruction need not preserve concrete states.
-/
set_option autoImplicit false
set_option warningAsError true

namespace Search.OrderedMap
universe u v w
variable {κ : Type u} {ν : Type v} {M : Type w}

structure ModifyOps (κ : Type u) (ν : Type v) (M : Type w) where
  empty : M
  modify : κ → (Option ν → Option ν) → M → M
  lookup : κ → M → Option ν

structure ModifyLaws (ops : ModifyOps κ ν M) (Valid : M → Prop) : Prop where
  empty_lookup : ∀ key, ops.lookup key ops.empty = none
  empty_valid : Valid ops.empty
  modify_lookup : ∀ key f m, Valid m →
    ops.lookup key (ops.modify key f m) = f (ops.lookup key m) ∧
      ∀ query, query ≠ key → ops.lookup query (ops.modify key f m) = ops.lookup query m
  modify_valid : ∀ key f m, Valid m → Valid (ops.modify key f m)

def ModifyOps.toDeleteOps (ops : ModifyOps κ ν M) : DeleteOps κ ν M where
  empty := ops.empty
  bind key value := ops.modify key (fun _ => some value)
  delete key := ops.modify key (fun _ => none)
  lookup := ops.lookup

def DeleteOps.toModifyOps (ops : DeleteOps κ ν M) : ModifyOps κ ν M where
  empty := ops.empty
  modify key f m :=
    match f (ops.lookup key m) with
    | none => ops.delete key m
    | some value => ops.bind key value m
  lookup := ops.lookup

theorem ModifyLaws.toDeleteOps_laws {ops : ModifyOps κ ν M} {Valid : M → Prop}
    (h : ModifyLaws ops Valid) : ValidDeleteLaws ops.toDeleteOps Valid where
  empty_lookup := h.empty_lookup
  empty_valid := h.empty_valid
  bind_lookup key value m hm := h.modify_lookup key (fun _ => some value) m hm
  bind_valid key value m hm := h.modify_valid key (fun _ => some value) m hm
  delete_lookup key m hm := h.modify_lookup key (fun _ => none) m hm
  delete_valid key m hm := h.modify_valid key (fun _ => none) m hm

theorem ValidDeleteLaws.toModifyOps_laws {ops : DeleteOps κ ν M} {Valid : M → Prop}
    (h : ValidDeleteLaws ops Valid) : ModifyLaws ops.toModifyOps Valid where
  empty_lookup := h.empty_lookup
  empty_valid := h.empty_valid
  modify_lookup key f m hm := by
    cases result : f (ops.lookup key m) with
    | none => simpa only [DeleteOps.toModifyOps, result] using h.delete_lookup key m hm
    | some value => simpa only [DeleteOps.toModifyOps, result] using h.bind_lookup key value m hm
  modify_valid key f m hm := by
    cases result : f (ops.lookup key m) with
    | none => simpa only [DeleteOps.toModifyOps, result] using h.delete_valid key m hm
    | some value => simpa only [DeleteOps.toModifyOps, result] using h.bind_valid key value m hm

/-- Equality of the entire raw record, without validity or law assumptions. -/
theorem DeleteOps.toDeleteOps_toModifyOps (ops : DeleteOps κ ν M) :
    ops.toModifyOps.toDeleteOps = ops := by
  cases ops
  rfl

namespace ModifyLaws
variable {ops : ModifyOps κ ν M} {Valid : M → Prop}

theorem lookup_modify (h : ModifyLaws ops Valid) [DecidableEq κ]
    (key : κ) (f : Option ν → Option ν) {m : M} (hm : Valid m) :
    (fun query => ops.lookup query (ops.modify key f m)) =
      Function.update (fun query => ops.lookup query m) key (f (ops.lookup key m)) :=
  Function.eq_update_iff.2 (h.modify_lookup key f m hm)

theorem round_trip_valid (h : ModifyLaws ops Valid)
    (key : κ) (f : Option ν → Option ν) {m : M} (hm : Valid m) :
    Valid (ops.toDeleteOps.toModifyOps.modify key f m) :=
  h.toDeleteOps_laws.toModifyOps_laws.modify_valid key f m hm

theorem round_trip_lookup (h : ModifyLaws ops Valid)
    (key : κ) (f : Option ν → Option ν) {m : M} (hm : Valid m) :
    (fun query => ops.lookup query (ops.toDeleteOps.toModifyOps.modify key f m)) =
      fun query => ops.lookup query (ops.modify key f m) := by
  classical
  exact (h.toDeleteOps_laws.toModifyOps_laws.lookup_modify key f hm).trans
    (h.lookup_modify key f hm).symm

end ModifyLaws
end Search.OrderedMap
