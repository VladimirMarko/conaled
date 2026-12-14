import Reader

/-! Unrequested entries of a snapshot cannot affect this validator. -/
namespace AuthorSource

def Visible (base live b l : Snapshot) (e : Entry) : Prop :=
  live e.key.2 = l e.key.2 ∧
    match e with
    | .use x => base (Entry.use x).key.2 = b (Entry.use x).key.2
    | .declare .. => True

theorem testEntry_visible {base live b l : Snapshot} {e : Entry}
    (h : Visible base live b l e) (g : Globals) :
    testEntry base live g e = testEntry b l g e := by
  obtain ⟨a, d⟩ := h
  unfold testEntry
  rw [a]
  cases e with
  | use x =>
    change base (Entry.use x).key.2 = b (Entry.use x).key.2 at d
    cases hl : l (Entry.use x).key.2 <;> simp only [d]
  | declare => rfl

theorem firstError_visible {base live b l : Snapshot} (g : Globals) (es : List Entry)
    (h : ∀ e ∈ es, Visible base live b l e) :
    firstError base live g es = firstError b l g es := by
  induction es generalizing g with
  | nil => rfl
  | cons e es ih =>
    rw [firstError, firstError, testEntry_visible (h e (by simp)) g,
      ih (e.key :: g) (fun t ht => h t (List.mem_cons_of_mem _ ht))]

theorem check_visible {base live b l : Snapshot} {bytes es}
    (r : readFile bytes = some es) (h : ∀ e ∈ es, Visible base live b l e) :
    check base live bytes = check b l bytes := by
  unfold check
  rw [r]
  dsimp only
  rw [firstError_visible [] es h]
end AuthorSource
