import SquareKit.FiniteService
import Applications.Incremental.Future

namespace CommandDemand
open SquareKit.FiniteService Incremental.Future

variable {S I O K V : Type}

def answersAt (p : Step S I O) (s : S) (i : I) := (p s i).1
def move (p : Step S I O) (s : S) (i : I) := (p s i).2

theorem answers_eq (p : Step S I O) :
    answers (move p) (answersAt p) = unfoldAt p := by
  funext s is i
  induction is generalizing s with
  | nil => rfl
  | cons j js ih => exact ih (move p s j)

theorem sufficient {p : Step S I O} {key : S → K}
    (h : Stable (move p) (answersAt p) key) : Refines key (unfoldAt p) :=
  answers_eq p ▸ h.least

def project (p : Step S I O) (view : O → V) : Step S I V :=
  fun s i => Prod.map view id (p s i)

theorem restrict (p : Step S I O) (view : O → V) :
    Refines (unfoldAt p) (unfoldAt (project p view)) := by
  have h (s : S) (is : List I) (i : I) :
      unfoldAt (project p view) s is i = view (unfoldAt p s is i) := by
    induction is generalizing s with
    | nil => rfl
    | cons j js ih => exact ih (move p s j)
  intro s t e
  funext is i
  rw [h,h,e]

theorem factors (key : S → K) (see : S → V) :
    Refines key see ↔ ∃ read : Set.range key → V,
      ∀ s, read ⟨key s,s,rfl⟩ = see s := by
  constructor
  · intro h
    exact ⟨fun k => see (Classical.choose k.property),
      fun s => h (Classical.choose_spec (show ∃ t, key t = key s from ⟨s,rfl⟩))⟩
  · rintro ⟨read,h⟩ s t e
    rw [← h s, ← h t, show (⟨key s,s,rfl⟩ : Set.range key) = ⟨key t,t,rfl⟩ from Subtype.ext e]

end CommandDemand
