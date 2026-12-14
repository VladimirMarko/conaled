import Examples.SelectorSource
import Pick

namespace Control
open SelectionTrial

def input := include_str "pick.forms"
def request : Request := ⟨.outer,.parity⟩

theorem selected : Corresponds input AuthorText.user_pick request := by
  refine ⟨by decide +kernel, ?_⟩
  intros
  rfl

theorem realized : recognize input = some request ∧
    ∀ x h y k, AuthorText.user_pick x h y k = request.eval x h y k :=
  selected.realizes

end Control
