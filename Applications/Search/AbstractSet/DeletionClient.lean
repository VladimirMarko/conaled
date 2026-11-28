import Applications.Search.AbstractSet.Deletion

/-!
# Observation-based comparison and the insert/insert/delete client

Recovered from `Applications/Collections/Set.lean` at donor commit
`20a5b5537a704be016d09e4eb31db0dad8a12d61`. Provenance and the upstream
BSD-3-Clause notice are retained in `docs/research/abstract-set-deletion.md`.
-/
set_option autoImplicit false
set_option warningAsError true

namespace Search.AbstractSet
universe u v w
variable {α : Type u} {S : Type v}

theorem DeleteLaws.member_execute_eq {T : Type w}
    {ops : DeleteOps α S} {other : DeleteOps α T}
    {observe : S → α → Prop} {observe' : T → α → Prop}
    {Valid : S → Prop} {Valid' : T → Prop}
    (laws : DeleteLaws ops observe Valid) (otherLaws : DeleteLaws other observe' Valid')
    (updates : List (Update α)) {s : S} {t : T}
    (hs : Valid s) (ht : Valid' t) (agree : observe s = observe' t) (x : α) :
    ops.member x (execute ops updates s) = other.member x (execute other updates t) := by
  apply laws.toLaws.member_eq otherLaws.toLaws
    (laws.execute_valid updates hs) (otherLaws.execute_valid updates ht)
  rw [laws.execute_observe updates hs, otherLaws.execute_observe updates ht, agree]

def client (ops : DeleteOps α S) (a b : α) (s : S) : S :=
  execute ops [.insert a, .insert b, .delete a] s

variable {ops : DeleteOps α S} {observe : S → α → Prop} {Valid : S → Prop}

theorem DeleteLaws.client_valid (laws : DeleteLaws ops observe Valid)
    (a b : α) {s : S} (hs : Valid s) : Valid (client ops a b s) :=
  laws.execute_valid _ hs

theorem DeleteLaws.client_observe (laws : DeleteLaws ops observe Valid)
    (a b : α) {s : S} (hs : Valid s) :
    observe (client ops a b s) = remove a (add b (add a (observe s))) :=
  laws.execute_observe _ hs

theorem DeleteLaws.member_client (laws : DeleteLaws ops observe Valid)
    (a b : α) {s : S} (hs : Valid s) (q : α) :
    ops.member q (client ops a b s) = true ↔ q ≠ a ∧ (q = b ∨ observe s q) := by
  rw [laws.member q _ (laws.client_valid a b hs), laws.client_observe a b hs]
  simp only [remove, add]
  tauto

theorem DeleteLaws.client_deleted (laws : DeleteLaws ops observe Valid)
    (a b : α) {s : S} (hs : Valid s) :
    ops.member a (client ops a b s) = false := by
  have h := laws.member_client a b hs a
  cases hval : ops.member a (client ops a b s) <;> simp_all

theorem DeleteLaws.client_second (laws : DeleteLaws ops observe Valid)
    (a b : α) {s : S} (hs : Valid s) (hne : b ≠ a) :
    ops.member b (client ops a b s) = true :=
  (laws.member_client a b hs b).mpr ⟨hne, Or.inl rfl⟩

theorem DeleteLaws.client_unaffected (laws : DeleteLaws ops observe Valid)
    (a b : α) {s : S} (hs : Valid s) (q : α) (ha : q ≠ a) (hb : q ≠ b) :
    ops.member q (client ops a b s) = ops.member q s := by
  apply Bool.eq_iff_iff.mpr
  rw [laws.member_client a b hs q, laws.member q s hs]
  simp [ha, hb]

theorem DeleteLaws.delete_absent (laws : DeleteLaws ops observe Valid)
    (a : α) {s : S} (hs : Valid s) (absent : ¬ observe s a) :
    observe (ops.delete a s) = observe s := by
  funext q
  apply propext
  rw [laws.delete a s hs q]
  exact ⟨And.right, fun h => ⟨fun heq => absent (heq ▸ h), h⟩⟩

theorem DeleteLaws.member_client_eq {T : Type w} {other : DeleteOps α T}
    {observe' : T → α → Prop} {Valid' : T → Prop}
    (laws : DeleteLaws ops observe Valid) (otherLaws : DeleteLaws other observe' Valid')
    (a b : α) {s : S} {t : T} (hs : Valid s) (ht : Valid' t)
    (agree : observe s = observe' t) (q : α) :
    ops.member q (client ops a b s) = other.member q (client other a b t) :=
  laws.member_execute_eq otherLaws _ hs ht agree q

/-- Only this bridge inherits the current relational API's common universe. -/
def DeleteLaws.clientSquare {α S : Type u} {ops : DeleteOps α S}
    {observe : S → α → Prop} {Valid : S → Prop}
    (laws : DeleteLaws ops observe Valid) (a b : α) :
    Relational.RelSquare (representation observe Valid) (representation observe Valid) :=
  Relational.compose (laws.deleteSquare a)
    (Relational.compose (laws.toLaws.insertSquare b) (laws.toLaws.insertSquare a))

end Search.AbstractSet
