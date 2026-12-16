import AuthorFile_SharedProof
import Installed
import ChangedCheck

namespace SharedOracle
open Projects Projects.P_SharedProof Projects.P_SharedThin

def back (p : Nat → Nat × Nat) (n : Nat) :=
  ((List.range n).map (fun i => (p i).1)).sum

def expo (p : Nat → Nat × Nat) (n : Nat) :=
  ((List.range n).map (back p)).sum

theorem twin :
    user_twinB = back PairCheck.answer ∧ user_twinE = expo PairCheck.answer :=
  ⟨(user_once user_x).trans (congrArg back P_Cross.user_exact),
   (user_twice user_x).trans (congrArg expo P_Cross.user_exact)⟩

theorem growth :
    user_growthB = back GrowthCheck.requested ∧ user_growthE = expo GrowthCheck.requested := by
  have h := P_Rapid.user_exact.trans (funext GrowthCheck.project_formula)
  exact ⟨(user_once user_y).trans (congrArg back h),
    (user_twice user_y).trans (congrArg expo h)⟩

def early (b : Nat → Nat) := ((List.range 4).map (fun i => b (i + 1))).sum

theorem checks :
    (user_twinB 0, user_twinE 0, user_growthB 0, user_growthE 0) = (0,0,0,0) ∧
    (user_twinB 4, user_twinE 4, early user_twinB) = (2,1,3) ∧
    (user_growthB 4, user_growthE 4, early user_growthB) = (7,4,11) := by
  rw [twin.1, twin.2, growth.1, growth.2]
  decide
#print axioms checks
end SharedOracle
