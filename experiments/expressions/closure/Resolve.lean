import Capture

/-! First matching module in a two-directory search. A missing earlier
entry is observable even though the eventual answer comes from later. -/
namespace Installation.Lookup
open Applications.Selection.CoordinateQueries

inductive Path where
  | first | second
  deriving DecidableEq

abbrev Cell := Option String

def search : Protocol 3 Cell Cell
  | [] => .inr 0
  | [(0, none)] => .inr 1
  | (_, v) :: _ => .inl v

def plan : Plan 3 Cell Path
  | 0 => .read .first
  | 1 => .read .second
  | _ => .compute search id

def files (a b : Cell) : Path → Cell
  | .first => a
  | .second => b

theorem earlier (s : String) (b : Cell) :
    Built plan (files (some s) b) [.first] 2 (some s) := by
  apply Built.compute (next := search) (input := id)
    (answers := fun _ => some s) (trace := [(0, some s)]) rfl
  · exact .query rfl (.done rfl)
  · intro j h
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at h
    subst j
    apply Built.read (k := Path.first) <;> first | rfl | simp

theorem fallback (b : Cell) :
    Built plan (files none b) [.first, .second] 2 b := by
  apply Built.compute (next := search) (input := id)
    (answers := fun i => if i = 0 then none else b) (trace := [(0, none), (1, b)]) rfl
  · exact .query rfl (.query rfl (.done rfl))
  · intro j h
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · apply Built.read (k := Path.first) <;> first | rfl | simp
    · apply Built.read (k := Path.second) <;> first | rfl | simp

/-- Any valid bound for a fallback records even the failed earlier probe. -/
theorem absence_required (b : Cell) (keys : List Path)
    (valid : Built plan (files none b) keys 2 b) : Path.first ∈ keys := by
  by_contra missing
  obtain ⟨s, diff⟩ : ∃ s : String, b ≠ some s := by
    by_cases e : b = some "x"
    · exact ⟨"y", by simp [e]⟩
    · exact ⟨"x", e⟩
  apply diff
  apply Built.reuse valid _ (earlier s b)
  apply List.map_inj_left.mpr
  intro k hk
  cases k with
  | first => exact (missing hk).elim
  | second => rfl

end Installation.Lookup
