import Bounded

set_option autoImplicit false
set_option warningAsError true

namespace Bounded
def sample := budget start 6
private theorem checkpoint : sample.2 = ⟨3,3,some 2⟩ := rfl
private theorem resume : budget sample.2 1 = ([.output (2,3)],⟨3,4,none⟩) := rfl
private theorem empty : budget sample.2 0 = ([],sample.2) := rfl
private theorem silence : (budget start 1).1 = [.quiet] := rfl
private theorem closed :
    run (serve tick) (some sample.2) [.close,.pull] = ([.ended,.ended],none) := rfl

#eval sample
#eval budget sample.2 0
#eval budget sample.2 1
#eval run (serve tick) (some sample.2) [.close,.pull]
end Bounded
