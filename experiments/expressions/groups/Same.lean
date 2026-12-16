import ExplicitOracle
import SelectedEvidence
import SharedOracle
import SharedSteps

open Projects

namespace ExposureAgreement

theorem any_input (s : Nat → Nat) :
    P_DirectRun.user_running s = P_Running.user_running s ∧
    P_Running.user_running s = Totals.running s := ⟨rfl,rfl⟩

def outputs (slowB fastB slowE fastE : Nat → Nat) := (slowB,fastB,slowE,fastE)

def direct := outputs P_DirectThin.user_backlog P_DirectThin.user_rapidBacklog
  P_DirectThin.user_exposure P_DirectThin.user_rapidExposure

def named := outputs P_Thin.user_slowB P_Thin.user_fastB P_Thin.user_slowE P_Thin.user_fastE

def specialized := outputs P_SharedThin.user_twinB P_SharedThin.user_growthB
  P_SharedThin.user_twinE P_SharedThin.user_growthE

theorem installed : direct = named ∧ named = specialized := ⟨rfl,rfl⟩

end ExposureAgreement
