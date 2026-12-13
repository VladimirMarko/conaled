import Std

/-! A finite language for assembling editable proof suggestions.
The logical guarantee concerns obligations. Lean checks rendered terms separately. -/
set_option autoImplicit false
set_option warningAsError true
namespace Discovery
universe u
variable {α : Type u}

/-- An author supplies literal text interleaved with requests. -/
inductive Recipe (α : Type u) where
  | text (s : String)
  | need (goal : α)
  | join (left right : Recipe α)

instance : Append (Recipe α) := ⟨Recipe.join⟩

structure Rule (α : Type u) where
  goal : α
  body : Recipe α

def Recipe.Requires (P : α → Prop) : Recipe α → Prop
  | .text _ => True
  | .need a => P a
  | .join l r => l.Requires P ∧ r.Requires P

def Valid (rules : List (Rule α)) (P : α → Prop) :=
  ∀ r ∈ rules, r.body.Requires P → P r.goal

structure Answer (rules : List (Rule α)) (goal : Recipe α) where
  term : String
  used : List α
  missing : List α
  correct : ∀ P, Valid rules P → (∀ a ∈ missing, P a) → goal.Requires P

variable {rs : List (Rule α)} {a : α}

theorem Answer.closed (x : Answer rs (.need a)) (h : x.missing = []) (P : α → Prop)
    (valid : Valid rs P) : P a :=
  x.correct P valid (by simp [h])

private def expand (visit : (a : α) → Answer rs (.need a)) :
    (body : Recipe α) → Answer rs body
  | .text s => ⟨s, [], [], fun _ _ _ => trivial⟩
  | .need a => visit a
  | .join l r =>
    let x := expand visit l
    let y := expand visit r
    ⟨x.term ++ y.term, x.used ++ y.used, x.missing ++ y.missing,
      fun P v h => ⟨x.correct P v (fun a ha => h a (List.mem_append_left _ ha)),
        y.correct P v (fun a ha => h a (List.mem_append_right _ ha))⟩⟩

private def pending (rs : List (Rule α)) (a : α) : Answer rs (.need a) :=
  ⟨"?", [], [a], fun _ _ h => h a (by simp)⟩

/-- Bound rule depth. Prefer fewer outstanding occurrences of premises.
List order breaks ties. An open result is a diagnostic, never a proof. -/
def request [DecidableEq α] (rs : List (Rule α)) :
    Nat → (a : α) → Answer rs (.need a)
  | 0, a => pending rs a
  | n+1, a =>
    let routes := rs.attach.filterMap fun r =>
      if h : r.val.goal = a then
        let x := expand (request rs n) r.val.body
        some (⟨x.term, a :: x.used, x.missing,
          fun P v m => (congrArg P h).mp (v r.val r.property (x.correct P v m))⟩ : Answer rs (.need a))
      else none
    match routes with
    | [] => pending rs a
    | x :: xs => xs.foldl (fun b y => if y.missing.length < b.missing.length then y else b) x

end Discovery

namespace Discovery
open Recipe

private def sample : List (Rule String) :=
  [⟨"result", need "missing"⟩, ⟨"result", text "f " ++ need "x"⟩, ⟨"x", text "v"⟩]

example : (request sample 1 "result").missing = ["missing"] := rfl
example : (request sample 2 "result").term = "f v" := rfl
example : (request sample 2 "result").missing = [] := rfl
example : (request sample 2 "result").used = ["result", "x"] := rfl

example (P : String → Prop) (h : Valid sample P) : P "result" :=
  (request sample 2 "result").closed rfl P h

end Discovery
