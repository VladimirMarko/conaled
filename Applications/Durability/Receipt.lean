import Applications.Durability.Batch

/-! Two ways to compare previously validated batches. The comparison
does not apply to unchecked packets or unrelated producer functions. -/
namespace Durability.Publication.Receipt
variable {I K V : Type} {keys : I → List K} {f : K → V}

theorem input_injective : Function.Injective (input (keys := keys) (f := f)) := by
  rintro ⟨i, _, rfl⟩ ⟨j, _, rfl⟩ eq
  change i = j at eq
  subst j
  rfl

/-- Explicit choice, leaving the structural implementation available. -/
def inputEq [DecidableEq I] : DecidableEq (Receipt keys f) :=
  input_injective.decidableEq

def submitInput [DecidableEq I] (h : List (Record (Receipt keys f)))
    (e : Record (Receipt keys f)) (cut : Cut) :=
  @submit _ inputEq h e cut

theorem submitInput_eq [DecidableEq I] [DecidableEq (Receipt keys f)]
    (h : List (Record (Receipt keys f))) (e : Record (Receipt keys f)) (cut : Cut) :
    submitInput h e cut = submit h e cut := by
  unfold submitInput
  rw [Subsingleton.elim (inputEq (keys := keys) (f := f)) (inferInstance : DecidableEq (Receipt keys f))]

def strip (r : Record (Receipt keys f)) : Record I :=
  ⟨r.session, r.id, r.payload.input⟩

theorem restore_strip (e : Record (Receipt keys f)) : localResult keys f (strip e) = e := by
  rcases e with ⟨s, i, x, _, rfl⟩
  rfl

theorem strip_injective : Function.Injective (strip (keys := keys) (f := f)) :=
  Function.LeftInverse.injective restore_strip

/-- An alternative representation stores only the captures and request
identities. Decoding recomputes all rows under fixed semantics. -/
def captures (keys : I → List K) (f : K → V) :
    SquareKit.Codec (List (Record (Receipt keys f))) (List (Record I)) where
  encode h := h.map strip
  decode h := some (h.map (localResult keys f))
  roundtrip h := by simp [List.map_map, Function.comp_def, restore_strip]

theorem lookup_strip (h : List (Record (Receipt keys f))) (key : Nat × Nat) :
    lookup key (h.map strip) = (lookup key h).map strip := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    simp only [List.map_cons, lookup, show (strip e).key = e.key from rfl]
    split <;> simp [ih]

/-- Equality includes the reply, append order, conflicts and both
interruption outcomes, even before restricting to reachable histories. -/
theorem submit_strip [DecidableEq I] (h : List (Record (Receipt keys f)))
    (e : Record (Receipt keys f)) (cut : Cut) :
    let t := submitInput h e cut
    submit (h.map strip) (strip e) cut = ⟨t.status, t.history.map strip⟩ := by
  dsimp only [submitInput]
  unfold submit
  rw [show (strip e).key = e.key from rfl, lookup_strip]
  cases lookup e.key h with
  | none => cases cut <;> simp
  | some old =>
    by_cases he : old = e
    · subst old
      simp
    · have hn : strip old ≠ strip e := fun eq => he (strip_injective eq)
      simp [he, hn]

end Durability.Publication.Receipt
