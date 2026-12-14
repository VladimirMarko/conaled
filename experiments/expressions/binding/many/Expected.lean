import Source

namespace SelectionTrial.Many.Trial

def names : Names := [("aa","ha"),("bb","hb"),("cc","hc")]
def target : Pick names.length := (⟨1,by decide⟩,.parity)

theorem spelling : (include_str "pick.forms") = source names target := by decide +kernel

def tests : Fin 2 → Input 3 := ![![2,2,3],![2,3,2]]

theorem tiny : Separates tests := by
  rw [criterion,Function.Injective]
  decide +kernel

end SelectionTrial.Many.Trial
