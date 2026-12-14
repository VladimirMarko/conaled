import Contract

namespace FrontChecks
open SquareKit.Author AuthorText Histories ChangeTrial

def referenceStep (a : Bool) : Word → Word
  | [] => []
  | false :: t => t ++ [a,true]
  | true :: t => t ++ [false]

def publish (w : Word) : Word := w ++ [true]

theorem authored (b : Letter) (t : Word) :
    user_privateUpdate (b :: t) = user_expected b t := user_nonempty b t

theorem all_inputs : user_privateUpdate = referenceStep user_accent := by
  funext w
  cases w with
  | nil => exact user_empty
  | cons b t =>
    rw [authored]
    cases b <;> simp [user_expected,referenceStep,byBit,snoc,red,blue]

theorem layout (x : Layout) (y : Word) (h : Represents x y) :
    Represents (user_layoutUpdate x) (referenceStep user_accent y) := by
  rw [← all_inputs]
  exact user_simulation x y h

theorem all_programs (p : Experiment) (g : Generated p) :
    p user_privateUpdate user_publicUpdate collect [] [] =
      (raw p).map (fun x => (project (referenceStep user_accent) publish x.1,x.2)) := by
  have sim : Wanted user_privateUpdate user_publicUpdate := user_respect
  rw [exact_runs _ _ sim p g, all_inputs]
  rfl

def advance (x : Layout) (b : Bool) :=
  if b then lastIn Layout layouts blue x else user_layoutUpdate x

theorem layout_fold (w : Word) (x : Layout) (y : Word) (h : Represents x y) :
    Represents (w.foldl advance x)
      (act (referenceStep user_accent) publish y w) := by
  induction w generalizing x y with
  | nil => exact h
  | cons b w ih =>
    cases b
    · exact ih _ _ (layout x y h)
    · exact ih _ _ (enqueued blue x y h)

example (w : Word) : Represents (w.foldl advance emptyLayout)
    (project (referenceStep user_accent) publish w) :=
  layout_fold w _ _ initialized

/-- Fixed FIFO command lists have a blind spot, independently of the reader. -/
theorem length_only (cs : Edits) (x y : Word) (h : x.length = y.length) :
    (reference cs x).length = (reference cs y).length := by
  induction cs generalizing x y with
  | nil => exact h
  | cons c cs ih =>
    cases c with
    | enqueue b => exact ih (x ++ [b]) (y ++ [b]) (by simp [h])
    | delete => exact ih x.tail y.tail (by simp [h])

theorem no_script : ¬∃ cs : Edits, reference cs = user_privateUpdate := by
  rintro ⟨cs,h⟩
  have eq := length_only cs [false] [true] rfl
  rw [h,all_inputs] at eq
  cases eq

def wrong (a : Bool) (w : Word) := referenceStep a (w.take 1)

example (a b : Bool) : wrong a [] = referenceStep a [] ∧
    wrong a [b] = referenceStep a [b] := ⟨rfl,rfl⟩

example (a : Bool) : wrong a [true,false] ≠ referenceStep a [true,false] := by
  cases a <;> decide

example : user_privateUpdate [false] = [user_accent,true] ∧
    user_privateUpdate [true] = [false] ∧
    user_privateUpdate [false,true,false] = [true,false,user_accent,true] ∧
    user_privateUpdate [true,false] = [false,false] := by decide +kernel

example : project user_privateUpdate user_publicUpdate [true,true,false] = [true,false] ∧
    project (wrong user_accent) publish [true,true,false] = [false] := by decide +kernel

end FrontChecks
