import Move
import Routes
import Canonical

namespace Weaving
open SingleDraw Projects SquareKit.Author

abbrev selected := permute P_Layer.user_first
def adjusted := OpenFold.restrict selected P_Second.user_both

theorem selected_slot (j : Fin 2) :
    selected.slot (.inr ()) (0 : Fin 3) j = Equiv.swap (0 : Fin 2) 1 j := rfl

theorem selected_code (t : Raw P_Second.user_second Bool) :
    SingleDraw.assemble P_Second.user_second adjusted.code (selected.operations.act t) =
      assemble P_Second.user_second P_Second.user_both.code t :=
  by
    unfold SingleDraw.assemble adjusted
    erw [← OpenFold.restrict_code selected P_Second.user_both (g := Layout),cancel]
    rfl

theorem twice_selected :
    SingleDraw.assemble P_Second.user_second adjusted.code (selected.operations.act P_Second.user_twiceLifted) =
      assemble P_TapeExample.user_lang P_TapeExample.user_code P_TapeExample.user_shared :=
  (selected_code _).trans Installed.selected

theorem projected_selected :
    SingleDraw.assemble P_Second.user_second adjusted.code (selected.operations.act P_ProjectedSecond.user_twiceLifted) =
      assemble P_TapeExample.user_lang P_TapeExample.user_code P_TapeExample.user_shared :=
  (selected_code _).trans Installed.projected_selected

end Weaving
