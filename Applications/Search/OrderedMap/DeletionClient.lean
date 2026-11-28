import Applications.Search.OrderedMap.DeletionInvariant

/-! Bind, bind, delete from arbitrary valid starts. Adapted from
`Applications/Collections/Map.lean` at donor
`20a5b5537a704be016d09e4eb31db0dad8a12d61`; source notice is retained in
`DeletionInvariant.lean`. -/
set_option autoImplicit false
set_option warningAsError true

namespace Search.OrderedMap
universe u v w z
variable {κ : Type u} {ν : Type v} {M : Type w} {N : Type z}

def deleteClient (ops : DeleteOps κ ν M) (a : κ) (x : ν) (b : κ) (y : ν)
    (m : M) : M :=
  ops.delete a (ops.bind b y (ops.bind a x m))

namespace ValidDeleteLaws
variable {ops : DeleteOps κ ν M} {Valid : M → Prop}

theorem client_intermediate_valid (h : ValidDeleteLaws ops Valid)
    (a : κ) (x : ν) (b : κ) (y : ν) {m : M} (hm : Valid m) :
    Valid (ops.bind a x m) ∧ Valid (ops.bind b y (ops.bind a x m)) ∧
      Valid (deleteClient ops a x b y m) := by
  have first := h.bind_valid a x m hm
  have second := h.bind_valid b y _ first
  exact ⟨first, second, h.delete_valid a _ second⟩

theorem client_lookup (h : ValidDeleteLaws ops Valid) [DecidableEq κ]
    (a : κ) (x : ν) (b : κ) (y : ν) {m : M} (hm : Valid m) :
    (fun query => ops.lookup query (deleteClient ops a x b y m)) =
      erase a (write b y (write a x (fun query => ops.lookup query m))) := by
  have states := h.client_intermediate_valid a x b y hm
  unfold deleteClient
  rw [h.lookup_delete a states.2.1, h.lookup_bind b y states.1, h.lookup_bind a x hm]

theorem client_lookup_deleted (h : ValidDeleteLaws ops Valid)
    (a : κ) (x : ν) (b : κ) (y : ν) {m : M} (hm : Valid m) :
    ops.lookup a (deleteClient ops a x b y m) = none :=
  h.lookup_delete_same a (h.client_intermediate_valid a x b y hm).2.1

theorem client_lookup_inserted (h : ValidDeleteLaws ops Valid)
    (a : κ) (x : ν) (b : κ) (y : ν) {m : M} (hm : Valid m) (hba : b ≠ a) :
    ops.lookup b (deleteClient ops a x b y m) = some y := by
  have states := h.client_intermediate_valid a x b y hm
  exact (h.lookup_delete_ne a states.2.1 b hba).trans
    (h.lookup_bind_same b y states.1)

theorem client_lookup_same (h : ValidDeleteLaws ops Valid)
    (a : κ) (x y : ν) {m : M} (hm : Valid m) :
    ops.lookup a (deleteClient ops a x a y m) = none :=
  h.client_lookup_deleted a x a y hm

theorem client_lookup_untouched (h : ValidDeleteLaws ops Valid)
    (a : κ) (x : ν) (b : κ) (y : ν) {m : M} (hm : Valid m)
    (query : κ) (ha : query ≠ a) (hb : query ≠ b) :
    ops.lookup query (deleteClient ops a x b y m) = ops.lookup query m := by
  have states := h.client_intermediate_valid a x b y hm
  exact (h.lookup_delete_ne a states.2.1 query ha).trans
    ((h.lookup_bind_ne b y states.1 query hb).trans
      (h.lookup_bind_ne a x hm query ha))

/-- This also covers infinite-support starts; only initial observations agree. -/
theorem client_observation_agrees (h : ValidDeleteLaws ops Valid)
    {other : DeleteOps κ ν N} {OtherValid : N → Prop}
    (ho : ValidDeleteLaws other OtherValid) (a : κ) (x : ν) (b : κ) (y : ν)
    {m : M} {n : N} (hm : Valid m) (hn : OtherValid n)
    (agree : (fun key => ops.lookup key m) = fun key => other.lookup key n) :
    (fun key => ops.lookup key (deleteClient ops a x b y m)) =
      fun key => other.lookup key (deleteClient other a x b y n) := by
  classical
  rw [h.client_lookup a x b y hm, ho.client_lookup a x b y hn, agree]

/-- Deleting an already absent key preserves observation, not necessarily state. -/
theorem delete_absent (h : ValidDeleteLaws ops Valid)
    (key : κ) {m : M} (hm : Valid m) (absent : ops.lookup key m = none) :
    (fun query => ops.lookup query (ops.delete key m)) = fun query => ops.lookup query m := by
  classical
  funext query
  by_cases hq : query = key
  · subst query
    exact (h.delete_lookup key m hm).1.trans absent.symm
  · exact (h.delete_lookup key m hm).2 query hq

end ValidDeleteLaws
end Search.OrderedMap
