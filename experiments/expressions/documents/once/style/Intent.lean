import LinkStyle

open AuthorText Style

def describe : Edit → user_Edit
  | .skip => user_skip
  | .chooseStyle b => user_paint b
  | .stamp => user_stamp
  | .seq p q => user_seq (describe p) (describe q)
  | .locally p => user_scope (describe p)

theorem all_meanings {e : user_Edit} (h : user_Generated e) : describe (recover e) = e := by
  refine h (fun p => describe (recover p) = p) rfl (fun _ => rfl) rfl ?_ ?_
  · intro p q u v
    exact congrArg₂ user_seq u v
  · intro p u
    exact congrArg user_scope u

example : describe exampleEdit = user_trial := all_meanings user_built
