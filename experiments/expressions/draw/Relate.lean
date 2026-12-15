import AuthorFile_Draw
import Ordinary

namespace SingleDraw.Ordinary
open SquareKit.Author SquareKit.DependentTheoryMaps Projects.P_TapeExample

def change : OperationMap sig user_lang where
  operation s xs := match s with
    | .take => .app user_take xs
    | .cat => .app user_cat xs
    | .save => .app user_save xs
  natural := by intro V W f s a; cases s <;> rfl

theorem meaning_map {S T : Binding} (m : OperationMap S T) {A : Type}
    (a : ActionOn S A) (b : ActionOn T A)
    (h : ∀ {V : Type} (ρ : V → A) (s : S.Symbol)
      (xs : ∀ i, Raw T (Extended (S.binds s i) V)),
      meaningOf T A b V ρ (m.operation s xs) =
        a s (fun i ys => meaningOf T A b _ (Sum.elim ys ρ) (xs i)))
    (V : Type) (ρ : V → A) (t : Raw S V) :
    meaningOf T A b V ρ (m.act t) = meaningOf S A a V ρ t := by
  induction t with
  | var x => rfl
  | app s xs ih =>
    rw [OperationMap.act,h]
    exact congrArg (a s) (funext fun i => funext fun ys => ih i (Sum.elim ys ρ))

theorem direct_same (V : Type) (ρ : V → Command) (t : Tree V) :
    meaningOf user_lang Command user_direct V ρ (change.act t) =
    meaningOf sig Command direct V ρ t :=
  meaning_map change direct user_direct (by intro W env s xs; cases s <;> rfl) V ρ t


theorem execute_same (t : Tree Bool) (x y w : Word) (s : Tail) (z : TailState s) :
    run (assemble user_lang user_code (change.act t)) x y w s z =
      run (assemble sig code t) x y w s z := by
  have a := user_checked (change.act t) x y w s z
  have b := execute t x y w s z
  unfold Exact evaluate at a b
  rw [direct_same] at a
  exact a.trans b.symm

variable {V : Type}

theorem change_take : change.act (take (V := V)) = user_read V := by
  refine congrArg (Expr.app (S := user_lang) (V := V) user_take) (funext fun i => ?_)
  exact Fin.elim0 i

theorem change_cat (x y : Tree V) : change.act (cat x y) =
    user_join V (change.act x) (change.act y) := by
  refine congrArg (Expr.app (S := user_lang) (V := V) user_cat) (funext fun i => ?_)
  change Fin 2 at i
  fin_cases i
  · exact change.act_rename Sum.inr x
  · exact change.act_rename Sum.inr y

theorem change_save (x : Tree V) (y : Tree (Extended 1 V)) :
    change.act (save x y) = user_bind V (change.act x) (change.act y) := by
  refine congrArg (Expr.app (S := user_lang) (V := V) user_save) (funext fun i => ?_)
  change Fin 2 at i
  fin_cases i
  · exact change.act_rename Sum.inr x
  · rfl

private theorem selects_shared : change.act copy = user_shared := by
  erw [copy,change_save,change_take,change_cat]
  rfl

private theorem selects_twice : change.act twice = user_twice := by
  rw [twice,change_cat,change_take]
  rfl

private theorem selects_skip : change.act skip = user_skip := by
  rw [skip,change_save,change_take]
  rfl

private theorem selects_nested : change.act nested = user_nested := by
  erw [nested,change_save,change_take,change_save,change_take,change_cat,change_cat]
  rfl

open Projects.P_Draw

theorem invoke_same (t : Tree Bool) {u : user_Tree Bool} (selected : change.act t = u)
    (r : Request) : user_run u r = invoke (assemble sig code t) r := by
  subst u
  exact execute_same t r.left r.right r.tape singleTail saved

theorem installed (r : Request) :
    entry_shared.execute r = invoke (assemble sig code copy) r ∧
    entry_twice.execute r = invoke (assemble sig code twice) r ∧
    entry_skip.execute r = invoke (assemble sig code skip) r ∧
    entry_nested.execute r = invoke (assemble sig code nested) r :=
  by
    simp only [entry_shared, entry_twice, entry_skip, entry_nested,
      user_sharedRun, user_twiceRun, user_skipRun, user_nestedRun]
    exact ⟨invoke_same copy selects_shared r, invoke_same twice selects_twice r,
      invoke_same skip selects_skip r, invoke_same nested selects_nested r⟩

end SingleDraw.Ordinary
