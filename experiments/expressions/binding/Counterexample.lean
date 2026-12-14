import Examples.SelectorSource
import Pick

/-! Both the rebinding and the changed library have a distinguishing input. -/
namespace Control
open SelectionTrial

theorem incorrect : ¬ Corresponds (include_str "pick.forms") AuthorText.user_pick
    ⟨.outer,.parity⟩ := by
  intro h
  have ne : AuthorText.user_pick 3 (by decide) 2 (by decide) ≠ 1 := by decide +kernel
  exact ne (h.2 3 (by decide) 2 (by decide))

end Control
