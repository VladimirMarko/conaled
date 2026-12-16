import Examples.UnaryTable

namespace UnaryBody
variable {I A B : Type}

/-- A small inductive invariant for the pair of word interpretations.
Extra rows are allowed if both tests pass there too. -/
def certifies [Fintype I] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (R : A → B → Prop) [DecidableRel R] (a : Model I A) (b : Model I B)
    (rows : List (Pair A B)) : Bool :=
  decide ((id,id) ∈ rows) && rows.all fun p => decide (
    Valid R a b p.1 p.2 ∧
    ∀ op, (a.step op ∘ p.1, b.step op ∘ p.2) ∈ rows)

variable [Fintype I] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {R : A → B → Prop} [DecidableRel R] {a : Model I A} {b : Model I B}

theorem certifies_eq_true_iff {rows : List (Pair A B)} :
    certifies R a b rows = true ↔ (id,id) ∈ rows ∧ ∀ p ∈ rows,
      Valid R a b p.1 p.2 ∧ ∀ op, (a.step op ∘ p.1, b.step op ∘ p.2) ∈ rows := by
  simp only [certifies, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]

theorem sound {rows : List (Pair A B)} (h : certifies R a b rows = true) :
    Transfers R a b := by
  rw [certifies_eq_true_iff] at h
  refine (transfers_iff R a b).mpr ?_
  intro w
  have inside : (a.run w,b.run w) ∈ rows := by
    induction w with
    | nil => exact h.1
    | cons op w ih => exact (h.2 _ ih).2 op
  exact (h.2 _ inside).1

theorem certificate_of_table {rows : List (Pair A B)}
    (mem : ∀ x, x ∈ rows ↔ x ∈ table a b) (ok : Transfers R a b) :
    certifies R a b rows = true := by
  rw [certifies_eq_true_iff]
  simp only [mem, mem_table]
  refine ⟨⟨[],rfl⟩, ?_⟩
  rintro _ ⟨w,rfl⟩
  exact ⟨(transfers_iff _ _ _).mp ok w, fun op => ⟨op :: w,rfl⟩⟩

theorem certificate_iff :
    (∃ rows, certifies R a b rows = true) ↔ Transfers R a b := by
  refine ⟨fun ⟨_,h⟩ => sound h, fun ok => ?_⟩
  exact ⟨(table a b).toList, certificate_of_table (fun _ => Finset.mem_toList) ok⟩

open VariantCheck

private def accepts (rows : List (Pair (Fin 4) (Fin 2))) :=
  certifies (I := Unit) (fun x y => report x = y) ⟨fun _ => swap,inspectBoth⟩ ⟨fun _ => id,sample⟩ rows

private theorem incomplete : accepts [(id,id)] = false := by decide +kernel

private theorem complete : accepts [(id,id),(swap,id)] = true := by decide +kernel

end UnaryBody
