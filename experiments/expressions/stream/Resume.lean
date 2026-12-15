import Answer

namespace LanguageWitnesses.WitnessTrie
universe u
variable {α : Type u} {P : Language α} {n : Nat}

def advance (m : Nat) : {P : Language α} → (u : List α) →
    WitnessTrie P (m + u.length) → WitnessTrie (derivativeWord P u) m
  | _, [], t => t
  | _, a :: u, .node _ ts => advance m u (ts a)

theorem lookup_advance (m : Nat) (u : List α) (t : WitnessTrie P (m + u.length))
    (v : List α) (hv : v.length ≤ m) :
    (advance m u t).lookup v hv =
      t.lookup (u ++ v) (by rw [List.length_append]; omega) := by
  induction u generalizing P with
  | nil => rfl
  | cons a u ih =>
    cases t with
    | node _ ts => exact ih (ts a)

def continueWith (t : WitnessTrie P n) (u : List α) :
    Option (Answers (derivativeWord P u) (n - u.length)) :=
  if h : u.length ≤ n then
    some (advance (n - u.length) u (cast (congrArg (WitnessTrie P) (Nat.sub_add_cancel h).symm) t)).lookup
  else none

theorem exhausted (t : WitnessTrie P n) (u : List α) :
    continueWith t u = none ↔ n < u.length := by
  simp [continueWith]

theorem lookup_cast {m : Nat} (t : WitnessTrie P n) (e : n = m)
    (w : List α) (h : w.length ≤ m) :
    (cast (congrArg (WitnessTrie P) e) t).lookup w h = t.lookup w (e.symm ▸ h) := by
  cases e
  rfl

theorem resume_exact (t : WitnessTrie P n) (u : List α) (h : u.length ≤ n) :
    continueWith t u = some (fun v hv =>
      t.lookup (u ++ v) (by rw [List.length_append]; omega)) := by
  rw [continueWith, dite_eq_left h]
  apply congrArg some
  funext v hv
  rw [lookup_advance, lookup_cast t (Nat.sub_add_cancel h).symm]

end LanguageWitnesses.WitnessTrie
