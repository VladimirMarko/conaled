import ReadTree

namespace HistoryFamily
open Histories Branches AuthorText SquareKit.Author

def ordered : Algebra := ⟨Answer, id, user_cat Runs⟩

def single : Family := fun A => user_val A.R false
def padded : Family := fun A => user_either A.R A.join (single A) (user_stop A.R A.zero)

theorem lost_fork : Built single ∧ Built padded ∧ single ordered = padded ordered ∧
    observe single ≠ observe padded := by
  refine ⟨.val false, Built.alt (.val false) .stop, rfl, ?_⟩
  exact Tree.noConfusion

/-- Pointwise generation permits an observer of the answer algebra itself. -/
noncomputable def sensitive : Family := by
  classical
  exact fun A => user_val A.R (decide (A.join A.zero A.zero = A.zero))

theorem pointwise (A : Algebra) :
    user_Generated A.R A.zero A.join (sensitive A) :=
  fun _ v _ _ _ _ _ => v _

def bit : Algebra := ⟨Bool, false, fun x _ => x⟩

theorem incompatible : ¬Uniform sensitive := by
  classical
  intro h
  have e := h free bit (fun x y => evalTree bit (fun b _ => b) x = y)
    rfl (fun _ _ _ _ e f => congrArg₂ bit.join e f) Eq id id id id
    (fun _ _ => id) (fun _ _ => id) Tree.leaf (fun b _ => b)
    (fun _ _ _ _ => rfl) [] [] rfl
  have d : free.join free.zero free.zero ≠ free.zero := Tree.noConfusion
  have a : bit.join bit.zero bit.zero = bit.zero := rfl
  simp only [sensitive,decide_eq_false d,decide_eq_true a,user_val,user_ret,evalTree] at e
  contradiction

end HistoryFamily
