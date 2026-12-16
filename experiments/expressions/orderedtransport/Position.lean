import Review

namespace Passage
variable {P L : Type}

/-- A mark points to the beginning of an actual two-path application. -/
theorem visible_call {src : List (Line P L)} {n : Nat} {f : String} {a : L}
    (h : (visits src)[n]? = some ⟨a, some f⟩) :
    ∃ pre rest b k, src = pre ++ ⟨.via f a b, k⟩ :: rest ∧ (visits pre).length = n := by
  induction src generalizing n with
  | nil => simp [visits] at h
  | cons l rest ih =>
    rw [visits, List.flatMap_cons, List.getElem?_append] at h
    split at h
    · rcases l with ⟨act, point⟩
      cases act with
      | single x => cases n <;> simp [Action.inspect] at h
      | via g x y =>
        match n with
        | 0 =>
          simp [Action.inspect] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨[], rest, y, point, rfl, rfl⟩
        | 1 => simp [Action.inspect] at h
        | _+2 => simp [Action.inspect] at h
    · rename_i outside
      obtain ⟨pre, tail, b, k, rfl, size⟩ := ih h
      refine ⟨l :: pre, tail, b, k, rfl, ?_⟩
      rw [visits, List.flatMap_cons, List.length_append]
      unfold visits at size
      omega

end Passage
