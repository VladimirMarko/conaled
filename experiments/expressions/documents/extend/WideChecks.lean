import Bridge

namespace EditExtension
open AuthorText DocumentEdit EditComparison

theorem exact_rows {p : user_Wide} (h : user_Extends p) :
    both convert (user_rowAct p user_start) = summarize (recoverWide p) := by
  apply (sample_iff _ _).mp
  have eq : decode (both convert (user_rowAct p user_start)) marker =
      user_decode (user_rowAct p user_start) marker :=
    Prod.ext (convert_lookup _ marker) (convert_lookup _ marker)
  exact eq.trans ((user_valid p h user_start marker).trans
    ((congrFun (views h snoc) marker).trans (exact_result _ marker).symm))

theorem exact_code {p : user_Wide} (h : user_Extends p) :
    user_wideCode p = lower (summarize (recoverWide p)) := by
  rw [← exact_rows h]
  exact congrArg₂ FirstOrderCompiler.Term.pair
    (convert_project (user_rowAct p user_start).1) (convert_project (user_rowAct p user_start).2)

def embedded (e : Edit) := user_embed (EditComparison.encode e)

theorem old_program (e : Edit) : user_Extends (embedded e) :=
  fun _ i _ _ _ => i _ (generated e)

def writeRows (r : Plan) :=
  user_splice (embedded (realize (r.1,(Field.body,[])) (.inr rfl)))
    (embedded (realize ((Field.heading,[]),r.2) (.inl rfl)))

theorem covered (r : Plan) : user_Extends (writeRows r) :=
  fun P i s l j => j _ _ (old_program _ P i s l j) (old_program _ P i s l j)

theorem any_code (r : Plan) : user_wideCode (writeRows r) = lower r := by
  have same : recoverWide (writeRows r) = realizeAll r :=
    congrArg₂ splice (earlier _) (earlier _)
  rw [exact_code (covered r), same, realized]

example : user_wideCode user_nested = lower (summarize (recoverWide user_nested)) :=
  exact_code user_certified

example : recoverWide user_newTrial = splice
    (inc (.seq (.copy .heading) (.add .heading true)))
    (inc (.seq (.copy .body) (.add .body false))) := by
  rw [inc_seq,inc_seq]
  rfl

example (d : Document) : user_extended user_newTrial d = (d.1 ++ [true],d.2 ++ [false]) := rfl

example (d : Document) : user_extended user_nested d = (d.1,d.1 ++ [true,false,false]) := by
  change (d.1,((d.1 ++ [true]) ++ [false]) ++ [false]) = _
  simp

#eval withTail (summarize (recoverWide user_nested)) marker [true]

end EditExtension
