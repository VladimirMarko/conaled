import Values

namespace ScopedTrial
open Branches SquareKit.DependentTheoryMaps
variable {V W : Type}

theorem subst_seq (p : Tree V) (q : Tree (Fin 1 ⊕ V)) (σ : V → Tree W) :
    Expr.subst σ (seq p q) = seq (Expr.subst σ p) (Expr.subst (Expr.lift σ) q) := by
  unfold seq
  rw [Expr.subst]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero =>
    change Expr.subst (Expr.lift σ) (Expr.rename Sum.inr p) = Expr.rename Sum.inr (Expr.subst σ p)
    rw [Expr.subst_rename, Expr.rename_subst]
    rfl
  | succ j => cases j using Fin.cases with
    | zero => rfl
    | succ k => exact Fin.elim0 k

def source : Tree (Fin 2) :=
  seq (.var 1) (seq (.var (.inl 0)) (.var (.inr (.inr 0))))

def exchange (i : Fin 2) : Tree (Fin 2) := .var (if i.val = 0 then 1 else 0)

def swapped : Tree (Fin 2) :=
  seq (.var 0) (seq (.var (.inl 0)) (.var (.inr (.inr 1))))

def captured : Tree (Fin 2) :=
  seq (.var 0) (seq (.var (.inl 0)) (.var (.inl 0)))

theorem exchange_exact : Expr.subst exchange source = swapped := by
  unfold source swapped
  rw [subst_seq, subst_seq]
  rfl

def unequal (i : Fin 2) := decide (i.val = 1)

theorem no_capture : Expr.subst exchange source ≠ captured := by
  rw [exchange_exact]
  intro h
  have e := congrArg (eval full unequal) h
  exact (by decide +kernel : eval full unequal swapped ≠ eval full unequal captured) e

theorem exchange_valid : discipline.Values exchange := fun _ => trivial

example : Program (Expr.subst exchange source) := by
  apply Discipline.Fits.subst _ exchange_valid
  unfold source
  apply program_seq
  · trivial
  · apply program_seq <;> trivial

example : ∃ p q : Tree Unit, p ≠ q ∧ ∀ event ρ, eval event ρ p = eval event ρ q := by
  refine ⟨.var (), branch (.var ()) (bit false) (bit true), ?_, ?_⟩
  · simp [branch]
  · intro event ρ
    rw [eval_branch]
    change single (ρ ()) = _
    cases ρ () <;> rfl

def choice : Tree Empty := alt (bit false) (bit true)
def twice (x : V) : Tree V :=
  seq (branch (.var x) (emit false) (emit true)) (.var (.inr x))

def once : Tree Empty := seq choice (twice (.inl 0))
def rerun : Tree Empty := Expr.subst (fun _ => choice) (twice ())

theorem allowed_once : Program once := by
  apply program_seq
  · apply program_alt <;> exact (value_bit _).relax
  · apply program_seq
    · apply program_branch
      · trivial
      · exact ⟨False.elim, fun i => Fin.elim0 i⟩
      · exact ⟨False.elim, fun i => Fin.elim0 i⟩
    · trivial

example : eval full Empty.elim once = [([false],false),([true],true)] := by decide +kernel
example : eval full Empty.elim rerun =
    [([false],false),([false],true),([true],false),([true],true)] := by decide +kernel

theorem invalid : ¬ discipline.Values (fun _ : Unit => choice) := by
  intro h
  obtain ⟨b,e⟩ := (h ()).1 trivial
  contradiction

theorem rejected : ¬ Program rerun := by
  intro h
  have a := h.2 ⟨0, by decide⟩
  have b := a.2 ⟨0, by decide⟩
  obtain ⟨_,e⟩ := b.1 ⟨rfl,rfl⟩
  contradiction

end ScopedTrial
