import Combined
import Ordinary

namespace SingleDraw
open OpenFold SquareKit.Author

abbrev Kit (S : Binding) := Checked compare S

def initial : Kit Ordinary.sig :=
  ⟨Ordinary.direct, Ordinary.code, Ordinary.compatible⟩

variable {S U : Binding}

theorem preserve (p : Kit S) (q : Kit U) (t : Raw S Bool) :
    assemble (Checked.join S U) (p.extend q).code ((Checked.inclusion S U).act t) =
      assemble S p.code t := by
  unfold assemble
  erw [p.compile q (g := Layout) (V := Bool)]

theorem replay (p : Kit S) (q : Kit U) (t : Raw S Bool) (x y w : Word)
    (s : List FirstOrderCompiler.Ty) (z : TailState s) :
    run (assemble (Checked.join S U) (p.extend q).code ((Checked.inclusion S U).act t))
      x y w s z = run (assemble S p.code t) x y w s z := by
  rw [preserve]

theorem correct (p : Kit S) (t : Raw S Bool) (x y w : Word)
    (s : List FirstOrderCompiler.Ty) (z : TailState s) :
    Exact (assemble S p.code t) (evaluate S p.direct t x y) x y w s z :=
  execute S p.direct p.code p.local_law t x y w s z

end SingleDraw
