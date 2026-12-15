import Examples.ExpressionLibrary

namespace SquareKit.Author

def pairAt.{u,v} (A : Type u) (B : Type v) : Type (max u v) := A × B
def pickAt.{u,v} (A : Type u) (B : Type v) (x : A) (_ : B) : A := x
def viaLift.{u,v} (A : Type u) (x : A) : A := (ULift.up.{v,u} x).down

def viaZero (A : Type) (x : A) := viaLift.{0,0} A x
def viaOne (A : Type) (x : A) := viaLift.{0,1} A x

theorem same_result : viaZero = viaOne := rfl

def noneLarge (P : Fin 0 → Type 1) : ∀ i, P i := eliminateNone.{1} P
def pairSL := pairAt.{0,1}
def pairLS := pairAt.{1,0}
def pickSL := pickAt.{0,1}
def pickLS := pickAt.{1,0}

def swapped.{u,v} (A : Type u) (B : Type v) (x : A) (y : B) :=
  pickAt B A y x

end SquareKit.Author
