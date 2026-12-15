import AuthorFile_Second
import AuthorFile_Imprint

namespace Installed
open SingleDraw OpenFold.Checked SquareKit.Author SquareKit.DependentTheoryMaps
open Projects
open P_Second

theorem selected :
    assemble user_second user_both.code user_twiceLifted =
      assemble P_TapeExample.user_lang P_TapeExample.user_code P_TapeExample.user_shared :=
  Eq.trans user_twiceKept P_Layer.user_keepshared

private theorem includes_second : user_second.binds (.inr ()) (0 : Fin 3) = 2 := rfl

private theorem includes_first : user_second.binds (.inl (.inr ())) (0 : Fin 2) = 1 := rfl

def align : OperationMap P_Layer.user_first P_Imprint.user_lang where
  operation s a := match s with
    | .inl k => .app (some k) a
    | .inr () => .app P_Imprint.user_imprint
        (Fin.cases (a (0 : Fin 2)) (Fin.cases (a (1 : Fin 2)) (fun i => Fin.elim0 i)))
  natural := by
    intro V W f s a
    rcases s with k | ⟨⟩
    · rfl
    · refine congrArg (Expr.app (S := P_Imprint.user_lang) (V := W) P_Imprint.user_imprint)
        (funext fun i => ?_)
      change Fin 2 at i
      fin_cases i <;> rfl

theorem same {V : Type} (ρ : V → Command) (t : Raw P_Layer.user_first V) :
    meaningOf P_Imprint.user_lang Command P_Imprint.user_direct V ρ (align.act t) =
      meaningOf P_Layer.user_first Command P_Layer.user_extended.direct V ρ t :=
  UnaryBody.meaning_map align P_Layer.user_extended.direct P_Imprint.user_direct
    (by intro W env s xs; rcases s with k | ⟨⟩ <;> rfl) V ρ t

end Installed
