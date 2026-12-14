import Expected
import Pick

namespace SelectionTrial.Many.Trial

theorem example_accepted : Admits (include_str "pick.forms") names target AuthorText.user_pick :=
  ⟨by decide +kernel,spelling,rfl⟩

end SelectionTrial.Many.Trial
