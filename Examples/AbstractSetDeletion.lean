import Applications.Search.AbstractSet.Boolean
import Applications.Search.AbstractSet.DeletionClient
import Examples.OrderedSetRefinement

/-!
# Checked clients of optional set deletion

The set portion of donor `Examples/SetMapContracts.lean` is recovered through
AbstractSet. See `docs/research/abstract-set-deletion.md` for coverage limits,
provenance, and the upstream licence.
-/
set_option autoImplicit false
set_option warningAsError true

namespace Examples.AbstractSetDeletion
open Search.AbstractSet

universe u
variable {α : Type u} [DecidableEq α]

theorem paired_client (s : Boolean.State α) (hs : Boolean.Valid s) (a b q : α) :
    Boolean.Valid (client Boolean.pairedOps a b s) ∧
    (Boolean.pairedOps.member q (client Boolean.pairedOps a b s) = true ↔
      q ≠ a ∧ (q = b ∨ Boolean.pairedObserve s q)) ∧
    Boolean.pairedOps.member q (client Boolean.pairedOps a b s) =
      Boolean.ops.member q (client Boolean.ops a b s.1) :=
  ⟨Boolean.paired_laws.client_valid a b hs, Boolean.paired_laws.member_client a b hs q,
    Boolean.paired_laws.member_client_eq Boolean.laws a b hs trivial rfl q⟩

theorem repeated_key (s : Boolean.State α) (hs : Boolean.Valid s) (a : α) :
    Boolean.pairedOps.member a (client Boolean.pairedOps a a s) = false :=
  Boolean.paired_laws.client_deleted a a hs

theorem second_key (s : Boolean.State α) (hs : Boolean.Valid s) (a b : α) (hne : b ≠ a) :
    Boolean.pairedOps.member b (client Boolean.pairedOps a b s) = true :=
  Boolean.paired_laws.client_second a b hs hne

theorem hidden_states (f : α → Bool) (a b q : α) :
    Boolean.Valid (f, 0) ∧ Boolean.Valid (f, 2) ∧
    (f, 0) ≠ (f, 2) ∧
    Boolean.pairedObserve (f, 0) = Boolean.pairedObserve (f, 2) ∧
    Boolean.pairedOps.member q (client Boolean.pairedOps a b (f, 0)) =
      Boolean.pairedOps.member q (client Boolean.pairedOps a b (f, 2)) := by
  have h0 : Boolean.Valid (f, 0) := ⟨0, rfl⟩
  have h2 : Boolean.Valid (f, 2) := ⟨1, rfl⟩
  refine ⟨h0, h2, ?_, rfl,
    Boolean.paired_laws.member_client_eq Boolean.paired_laws a b h0 h2 rfl q⟩
  intro h
  have := congrArg Prod.snd h
  exact Nat.noConfusion this

omit [DecidableEq α] in
theorem odd_invalid (f : α → Bool) : ¬ Boolean.Valid (f, 1) := Nat.not_even_one

/-- The actual composed squares act on arbitrary related initial meanings. -/
theorem client_square (s : Boolean.State α) (contents : Set α)
    (h : (representation Boolean.pairedObserve Boolean.Valid).Rel s contents) (a b : α) :
    (representation Boolean.pairedObserve Boolean.Valid).Rel
      (client Boolean.pairedOps a b s) (remove a (add b (add a contents))) :=
  (Boolean.paired_laws.clientSquare a b).preserves h

theorem primitive_schemas (s : Boolean.State α) (contents : Set α)
    (h : (representation Boolean.pairedObserve Boolean.Valid).Rel s contents) (a q : α) :
    (representation Boolean.pairedObserve Boolean.Valid).Rel
      (Boolean.pairedOps.insert a s) (add a contents) ∧
    (representation Boolean.pairedObserve Boolean.Valid).Rel
      (Boolean.pairedOps.delete a s) (remove a contents) ∧
    (Boolean.pairedOps.member q s = true ↔ contents q) :=
  ⟨(Boolean.paired_laws.toLaws.insertSquare a).preserves h,
    (Boolean.paired_laws.deleteSquare a).preserves h,
    (Boolean.paired_laws.member q s h.1).trans (h.2 q)⟩

theorem initialized :
    (representation Boolean.pairedObserve Boolean.Valid).Rel
      (Boolean.pairedOps.empty : Boolean.State α) (∅ : Set α) :=
  ⟨Boolean.paired_laws.empty_valid, fun q => ⟨Boolean.paired_laws.empty q, False.elim⟩⟩

/-- Initialization does not need an inhabitant of the key type. -/
example : Boolean.Valid (Boolean.pairedOps.empty : Boolean.State Empty) :=
  Boolean.paired_laws.empty_valid

def finalState : Boolean.State (Fin 2) := client Boolean.pairedOps 0 1 Boolean.pairedOps.empty

theorem final_valid : Boolean.Valid finalState :=
  Boolean.paired_laws.client_valid 0 1 Boolean.paired_laws.empty_valid

example : Boolean.pairedOps.member 0 finalState = false ∧
    Boolean.pairedOps.member 1 finalState = true ∧ finalState.2 = 6 :=
  ⟨Boolean.paired_laws.client_deleted 0 1 Boolean.paired_laws.empty_valid,
    Boolean.paired_laws.client_second 0 1 Boolean.paired_laws.empty_valid (by decide), rfl⟩

/-- This deletion is absent: the three-operation client has already removed 0. -/
theorem absent_after_client :
    Boolean.Valid (Boolean.pairedOps.delete 0 finalState) ∧
    Boolean.pairedObserve (Boolean.pairedOps.delete 0 finalState) =
      Boolean.pairedObserve finalState ∧
    (Boolean.pairedOps.delete 0 finalState).2 = 8 ∧
    Boolean.pairedOps.delete 0 finalState ≠ finalState := by
  have absent : ¬ Boolean.pairedObserve finalState 0 := by
    rw [← Boolean.paired_laws.member 0 finalState final_valid]
    rw [finalState, Boolean.paired_laws.client_deleted 0 1 Boolean.paired_laws.empty_valid]
    decide
  refine ⟨Boolean.paired_laws.delete_valid 0 finalState final_valid,
    Boolean.paired_laws.delete_absent 0 final_valid absent, rfl, ?_⟩
  intro h
  have : (8 : Nat) = 6 := congrArg Prod.snd h
  omega

def withThird : Boolean.State Nat := (Function.update (fun _ => false) 2 true, 0)

theorem retains_third :
    Boolean.pairedOps.member 2 (client Boolean.pairedOps 0 1 withThird) = true := by
  rw [Boolean.paired_laws.client_unaffected 0 1
    (s := withThird) ⟨0, rfl⟩ 2 (by decide) (by decide)]
  rfl

/-- The existing ordered-tree deletion implementation agrees with a matching
Boolean function; arbitrary functions need not have finite tree realizations. -/
theorem tree_agreement {α : Type u} [LinearOrder α]
    (t : BinaryTree α) (ht : Search.OrderedTree.Ordered t) (f : α → Bool)
    (agree : Trees.setTree t = Boolean.observe f) (a b q : α) :
    Search.OrderedTree.deleteOps.member q (client Search.OrderedTree.deleteOps a b t) =
      Boolean.ops.member q (client Boolean.ops a b f) :=
  Search.OrderedTree.delete_set_laws.member_client_eq Boolean.laws a b ht trivial agree q

/-- Nat keys and Boolean functions live in Type; this tree carrier lives in Type 1. -/
theorem higher_universe_agreement (t : Examples.OrderedSetRefinement.LiftedSet)
    (f : Nat → Bool)
    (agree : Examples.OrderedSetRefinement.liftedSetObserve t = Boolean.observe f)
    (updates : List (Update Nat)) (q : Nat) :
    Examples.OrderedSetRefinement.liftedSetOps.member q
        (execute Examples.OrderedSetRefinement.liftedSetOps updates t) =
      Boolean.ops.member q (execute Boolean.ops updates f) :=
  Examples.OrderedSetRefinement.liftedSetOps_laws.member_execute_eq
    Boolean.laws updates trivial trivial agree q

end Examples.AbstractSetDeletion
