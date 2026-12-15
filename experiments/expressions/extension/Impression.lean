import Kit

namespace Impressions
open SingleDraw OpenFold.Checked SquareKit.Author SquareKit.DependentTheoryMaps

def stamp : Binding where
  Symbol := Unit
  arity _ := 2
  binds _ i := if i.val == 0 then 1 else 0

def extra : Kit stamp where
  direct _ p := thenDo true 1 (p (1 : Fin 2)) (p (0 : Fin 2))
  code g _ q := compileThen g true 1 (q (1 : Fin 2)) (q (0 : Fin 2))
  local_law _ := by
    intro g ρ p q h
    exact then_ok g ρ true 1 _ _ _ _ (h (1 : Fin 2)) (h (0 : Fin 2))

abbrev sig := join Ordinary.sig stamp
def first : Kit sig := initial.extend extra
def old := inclusion Ordinary.sig stamp

end Impressions
