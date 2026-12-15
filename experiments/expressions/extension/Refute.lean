import Select

namespace Weaving
open SingleDraw SquareKit.Author OpenFold.Checked

def fewer : Binding where
  Symbol := Unit
  arity _ := 3
  binds _ i := if i.val == 0 then 1 else 0

private theorem wrong_count :
    ¬ ∀ (i : Fin 3), fewer.binds () i = triple.binds () i := by
  intro h
  exact absurd (show 1 = 2 from h 0) (by decide)

def altered : ActionOn Ordinary.sig Command
  | .take, _ => constant []
  | .cat, p => Ordinary.direct .cat p
  | .save, p => Ordinary.direct .save p

private theorem wrong_action :
    ¬ ∀ t : Ordinary.Tree Bool,
      evaluate Ordinary.sig altered t [] [] = evaluate sig both.direct (lift t) [] [] := by
  intro h
  have e := congrFun (h Ordinary.take) []
  change (some ([],[]) : Answer) = none at e
  cases e

private theorem not_local : ¬ OpenFold.Local compare altered Ordinary.code Ordinary.Symbol.take := by
  intro h
  have l := h [.base] ((),some []) (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  have d := congrArg Prod.fst (l (.var .here) [] rfl)
  change none = (some [] : Cell) at d
  cases d

end Weaving
