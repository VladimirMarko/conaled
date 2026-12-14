import Equivalent

namespace EditComparison
open DocumentEdit AuthorText

example : recover user_trial = trial := rfl
example : user_probe = marker := rfl
example : user_answer = answer := rfl
example : user_exampleRun = (answer,[true],()) := user_checked

theorem example_all (d : Document) {s} (z : StackMachine.Stack Word s) :
    user_machine user_trial s d z = ((d.1,d.1 ++ [true,false]),z) :=
  (agreement user_built d z).trans (congrArg (fun t => (t,z)) (trial_result d))

/-- Transfer the independent controls along the public encoding. -/
theorem runs (e : Edit) (d : Document) :
    (user_machine (encode e) [] d ()).1 = run e d := by
  rw [agreement (generated e),recover_encode]

theorem tail_input (w : Word) : SquareKit.Author.pushTail w = (w,()) := rfl

example (d : Document) :
    (user_machine (encode (.scoped (.add .heading true))) [] d ()).1 = d := by
  rw [runs,append_scoped]
  rfl

example :
    (user_machine (encode (.seq (.scoped (.add .heading true)) (.copy .heading))) [] blank ()).1 ≠
    (user_machine (encode (.seq (.add .heading true) (.copy .heading))) [] blank ()).1 := by
  rw [runs,runs]
  change ¬@Eq Document _ _
  decide

theorem erased : ¬∃ count : user_Plan → Nat,
    ∀ p : user_Edit, user_Generated p → count (user_plan p) = writes (recover p) := by
  rintro ⟨count,h⟩
  have z := h _ (generated .skip)
  have o := h _ (generated (.scoped (.add .heading true)))
  exact Nat.zero_ne_one (z.symm.trans o)


example : (user_machine (encode wrongCopy) [] ([],[true]) ()).1 = run trial ([],[true]) := by
  rw [runs]
  rfl

example : (user_machine (encode wrongCopy) [] blank ()).1 ≠ run trial blank := by
  rw [runs]
  change ¬@Eq Document _ _
  decide

example : (user_machine (encode early) [] marker ()).1 ≠ run trial marker := by
  rw [runs]
  change ¬@Eq Document _ _
  decide

example (e : Edit) (d : Document) :
    (user_machine (encode (.scoped (.scoped e))) [] d ()).1 = run (.scoped e) d := by
  rw [runs,nested]

theorem member {p : user_Edit} (h : user_Generated p) : Member (user_direct p) :=
  ⟨both convert (user_plan p),funext fun d => (user_correct p h d).symm.trans
    (Prod.ext (convert_lookup (user_plan p).1 d) (convert_lookup (user_plan p).2 d)).symm⟩

example : forged marker = user_direct user_trial marker := rfl

example {p : user_Edit} (h : user_Generated p) : user_direct p ≠ forged := by
  intro he
  exact outside (he ▸ member h)

example {p : user_Edit} (h : user_Generated p) : user_direct p ≠ decode exchange := by
  intro he
  exact impossible ⟨_,(faithful h).symm.trans he⟩

#eval user_exampleRun
#eval withTail (plan trial) marker [true]

end EditComparison
