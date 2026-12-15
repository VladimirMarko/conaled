import FromDirect
import Relate
import AuthorFile_Postcard

namespace PostcardReference
open SingleDraw SingleDraw.Postcard SquareKit.Author SquareKit.DependentTheoryMaps
open Projects.P_Imprint Projects.P_Postcard

def change : OperationMap lang user_lang where
  operation s xs := match s with
    | .old .take => .app (some Projects.P_TapeExample.user_take) xs
    | .old .save => .app (some Projects.P_TapeExample.user_save) xs
    | .old .cat => .app (some Projects.P_TapeExample.user_cat) xs
    | .imprint => .app user_imprint (Fin.cases (xs (0 : Fin 2))
      (Fin.cases (xs (1 : Fin 2)) (fun i => Fin.elim0 i)))
  natural := by
    intro V W f s a
    rcases s with ((_ | _ | _) | _)
    · rfl
    · rfl
    · rfl
    · refine congrArg (Expr.app (S := user_lang) (V := W) user_imprint) (funext fun i => ?_)
      change Fin 2 at i
      fin_cases i <;> rfl

theorem meaning (V : Type) (ρ : V → Command) (t : Postcard.Tree V) :
    meaningOf user_lang Command user_direct V ρ (change.act t) =
      meaningOf lang Command direct V ρ t :=
  Ordinary.meaning_map change direct user_direct
    (by intro W env s xs; rcases s with ((_ | _ | _) | _) <;> rfl) V ρ t

theorem execution (t : Postcard.Tree Bool) (x y w : Word) (s : Tail) (z : TailState s) :
    run (assemble user_lang user_code (change.act t)) x y w s z =
      run (assemble lang code t) x y w s z := by
  have h := user_checked (change.act t) x y w s z
  unfold Exact evaluate at h
  rw [meaning] at h
  exact h.trans (checked t x y w s z).symm

variable {V : Type}

theorem change_take : change.act (take (V := V)) = user_read V := by
  refine congrArg (Expr.app (S := user_lang) (V := V) (some Projects.P_TapeExample.user_take)) (funext fun i => ?_)
  exact Fin.elim0 i

theorem change_cat (x y : Postcard.Tree V) : change.act (cat x y) =
    user_join V (change.act x) (change.act y) := by
  refine congrArg (Expr.app (S := user_lang) (V := V) (some Projects.P_TapeExample.user_cat)) (funext fun i => ?_)
  change Fin 2 at i
  fin_cases i
  · exact change.act_rename Sum.inr x
  · exact change.act_rename Sum.inr y

theorem change_save (x : Postcard.Tree V) (y : Postcard.Tree (Extended 1 V)) :
    change.act (save x y) = user_bind V (change.act x) (change.act y) := by
  refine congrArg (Expr.app (S := user_lang) (V := V) (some Projects.P_TapeExample.user_save)) (funext fun i => ?_)
  change Fin 2 at i
  fin_cases i
  · exact change.act_rename Sum.inr x
  · rfl


theorem change_imprint (x : Postcard.Tree (Extended 1 V)) (y : Postcard.Tree V) :
    change.act (Postcard.imprint x y) =
      user_printOn V (change.act x) (change.act y) := by
  refine congrArg (Expr.app (S := user_lang) (V := V) user_imprint) (funext fun i => ?_)
  change Fin 2 at i
  fin_cases i
  · rfl
  · exact change.act_rename Sum.inr y

theorem selects : change.act postcard = user_postcard := by
  erw [postcard,change_save,change_take,change_imprint,change_cat,change_cat,change_cat,
    change_cat,change_take,change_take]
  rfl

theorem project (r : Request) : Projects.P_Postcard.entry_postcard.execute r = reply r := by
  simp only [Projects.P_Postcard.entry_postcard,user_postcardRun]
  rw [← selects]
  have h := ordinary r
  simp only [Postcard.entry_postcard,postcardRun,invoke] at h
  unfold invoke
  rw [execution]
  exact h

end PostcardReference
