import Installed
import AuthorFile_DirectSecond
import AuthorFile_ProjectedSecond

namespace Installed
open Projects SingleDraw SquareKit.Author

theorem identical : P_DirectSecond.user_both = P_Second.user_both := rfl

theorem same_inclusion (t : Raw P_Layer.user_first Bool) :
    P_DirectSecond.user_included t = P_Second.user_included t := rfl

theorem direct_selected :
    assemble P_DirectSecond.user_second P_DirectSecond.user_both.code P_DirectSecond.user_twiceLifted =
      assemble P_TapeExample.user_lang P_TapeExample.user_code P_TapeExample.user_shared :=
  Eq.trans P_DirectSecond.user_twiceKept P_DirectLayer.user_keepshared

theorem projected_map (S U : Binding) :
    P_Projection.user_inclusion S U = OpenFold.Checked.inclusion S U := rfl

theorem projected_first (t : Raw P_TapeExample.user_lang Bool) :
    P_ProjectedLayer.user_included t = P_DirectLayer.user_included t := rfl

theorem projected_second (t : Raw P_Layer.user_first Bool) :
    P_ProjectedSecond.user_included t = P_DirectSecond.user_included t := rfl

theorem projected_selected :
    assemble P_ProjectedSecond.user_second P_ProjectedSecond.user_both.code
      P_ProjectedSecond.user_twiceLifted =
      assemble P_TapeExample.user_lang P_TapeExample.user_code P_TapeExample.user_shared :=
  Eq.trans P_ProjectedSecond.user_twiceKept P_ProjectedLayer.user_keepshared

end Installed
