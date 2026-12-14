import Contract

namespace ChangeTrial
open SquareKit.Author AuthorText Histories

theorem accepted : Wanted user_privateUpdate user_publicUpdate :=
  user_respect

theorem same_hidden : user_firstWord.filter id = user_secondWord.filter id := by
  decide +kernel

theorem separates :
    project user_privateUpdate user_publicUpdate user_firstWord ≠
    project user_privateUpdate user_publicUpdate user_secondWord := by
  decide +kernel

theorem certified (p : Experiment) (g : Generated p) :
    p user_privateUpdate user_publicUpdate collect [] [] =
      (raw p).map (fun x => (project user_privateUpdate user_publicUpdate x.1,x.2)) :=
  exact_runs _ _ accepted p g

end ChangeTrial
