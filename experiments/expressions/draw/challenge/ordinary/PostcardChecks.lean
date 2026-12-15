import Postcard

namespace SingleDraw.Postcard
open FirstOrderCompiler SquareKit.Author

/-- The outer save draws a, the source draws b and the body draws c. -/
theorem postcard_result (x y w : Word) (s : Tail) (z : TailState s) :
    run (assemble lang code postcard) x y w s z =
    (pack (match w with
      | a :: b :: c :: rest => some ((x ++ [b]) ++ ((x ++ [b]) ++ (c :: a :: y)), rest)
      | _ => none), z) := by
  refine (checked postcard x y w s z).trans ?_
  match w with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ => rfl

private theorem ignored (x y : Word) (s : Tail) (z : TailState s) :
    run (assemble lang code (imprint (.var (.inr true)) take)) x y [] s z =
    ((none, none), z) := by
  exact (checked _ x y [] s z).trans rfl

private theorem repeated (x y : Word) (s : Tail) (z : TailState s) :
    run (assemble lang code
      (imprint (cat (.var (.inl 0)) (.var (.inl 0))) take)) x y [false] s z =
    ((some [false, false, false], some []), z) := by
  exact (checked _ x y [false] s z).trans rfl

private theorem embedded_examples (x y w : Word) (s : Tail) (z : TailState s) :
    let test := fun t => run (assemble lang code t) x y w s z
    let old := fun t => run (assemble Ordinary.sig Ordinary.code t) x y w s z
    test shared = old Ordinary.copy ∧ test twice = old Ordinary.twice ∧
    test skip = old Ordinary.skip ∧ test nested = old Ordinary.nested :=
  ⟨embed_run Ordinary.copy x y w s z, embed_run Ordinary.twice x y w s z,
    embed_run Ordinary.skip x y w s z, embed_run Ordinary.nested x y w s z⟩

end SingleDraw.Postcard
