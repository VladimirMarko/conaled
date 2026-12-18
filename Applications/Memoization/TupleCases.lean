/-! # Selecting a tuple entry under strict evaluation -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Memoization.TupleCases

inductive Mode
  | induction
  | direct
  | predecessor
  deriving Repr, DecidableEq

universe u
variable {α : Type u} {n : Nat}

def select (m : Mode) (a : α) (tail : Fin n → α) (i : Fin (n+1)) : α :=
  match m with
  | .induction => Fin.cases a tail i
  | .direct => match i with
    | ⟨0,_⟩ => a
    | ⟨j+1,h⟩ => tail ⟨j,Nat.lt_of_succ_lt_succ h⟩
  | .predecessor => if h : i = 0 then a else tail (i.pred h)

theorem select_zero (m : Mode) (a : α) (tail : Fin n → α) : select m a tail 0 = a := by
  cases m <;> rfl

theorem select_succ (m : Mode) (a : α) (tail : Fin n → α) (i : Fin n) :
    select m a tail i.succ = tail i := by
  cases m with
  | induction => rfl
  | direct => rfl
  | predecessor => rw [select,dite_eq_right (Fin.succ_ne_zero i)]; rfl

/-- A chain of selectors implementing one finite lookup. -/
def chain (m : Mode) : (xs : List α) → Fin xs.length → α
  | [] => Fin.elim0
  | a :: xs => select m a (chain m xs)

theorem chain_get (m : Mode) (xs : List α) (i : Fin xs.length) :
    chain m xs i = xs.get i := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons a xs ih =>
    cases i using Fin.cases with
    | zero => exact select_zero m a _
    | succ i => exact (select_succ m a _ i).trans (ih i)

/-- Number of entered selectors in a strict model. At an induction
node the predecessor computation is evaluated before the tail call.
The other two routes visit only the selected child. -/
def visits (m : Mode) : (k : Nat) → Fin k → Nat
  | 0 => Fin.elim0
  | k+1 =>
    match m with
    | .induction => Fin.induction 1 (fun j prev => prev + visits .induction k j)
    | .direct => select .direct 1 (fun j => 1 + visits .direct k j)
    | .predecessor => select .predecessor 1 (fun j => 1 + visits .predecessor k j)

theorem visits_eq (m : Mode) (k : Nat) (i : Fin k) :
    visits m k i = if m = .induction then 2 ^ i.val else i.val + 1 := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    induction i using Fin.induction with
    | zero => cases m <;> rfl
    | succ i hi =>
      cases m with
      | induction =>
        change visits .induction (k+1) i.castSucc + visits .induction k i = _
        simp only [hi,ih,Fin.val_castSucc,Fin.val_succ,Nat.pow_succ,↓reduceIte]
        omega
      | direct | predecessor =>
        rw [visits,select_succ]
        simp [ih,Nat.add_comm]

end Applications.Memoization.TupleCases
