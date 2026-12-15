import AuthorFile_Pair

open SquareKit.Author Projects

/-- Same selected result for every input, with a literal saved word. -/
theorem compensated (x y : Word) :
    P_Pair.entry_words.execute (x,y) =
      (((x ++ y) ++ x) ++ (x ++ y),[true,true],()) :=
  P_Pair.entry_words.correct (x,y)
