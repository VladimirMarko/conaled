import Forget

namespace LanguageWitnesses
open IndexedCompositional
universe u v
variable {α : Type u} {M : Type v}

abbrev Amb (P : Language α) : Language α := fun w => P w ⊕ P w

def choose {A : Type u} (right : Bool) : Decision A → Decision (A ⊕ A)
  | .yes x => .yes (if right then .inr x else .inl x)
  | .no h => .no (Sum.elim h h)

inductive Marked (M : Type v) : Index α → Type (max (u+1) v) where
  | mk {P : Language α} {n} (m : M) (t : WitnessTrie P n) : Marked M (Amb P,n)

def mark (pick : M → Bool) (step : M → α → M) :
    behavior.Coalgebra (Marked (α := α) M)
  | _, .mk m (.leaf d) => (choose (pick m) d, fun a => nomatch a)
  | _, .mk m (.node d ts) =>
    (choose (pick m) d, fun a => .mk (step m a) (ts a))

theorem read_mark (pick : M → Bool) (step : M → α → M)
    {P : Language α} {n} (m : M) (t : WitnessTrie P n) (w : List α) (h : w.length ≤ n) :
    read (mark pick step) (.mk m t) w h =
      choose (pick (w.foldl step m)) (t.lookup w h) := by
  induction w generalizing P n m with
  | nil => cases t <;> rfl
  | cons a w ih =>
    cases t with
    | leaf => exact False.elim (Nat.not_succ_le_zero _ h)
    | node d ts => exact ih (step m a) (ts a) (Nat.le_of_succ_le_succ h)

end LanguageWitnesses
