import Examples.ExpressionLibrary
set_option autoImplicit false
namespace Direct
open SquareKit.Author

def twice : Arrow := after shift shift
def follow : Arrow → Arrow := fun pre => after pre twice
def left : Arrow := follow identity
def right : Arrow := follow shift
def result (m : Table) (f : Arrow) (p : Code) : Point :=
  observe m (interpret f p) low low
def Agree (m : Table) (p : Code) : Prop :=
  evenOdd (result m left p) = evenOdd (result m right p)
theorem staged (f : Arrow) (p : Code) :
    interpret (follow f) p = interpret twice (interpret f p) :=
  stages f twice p
theorem first : result swap left initial = low := rfl
theorem second : result swap right initial = high := rfl
theorem separated : result swap left initial ≠ result swap right initial := by decide +kernel
theorem accepts : Agree swap initial ∧ Agree fixed initial := ⟨rfl,rfl⟩
def short (pre : Arrow) : Arrow := after pre twice
theorem equivalent : follow = short := rfl
theorem two_steps : interpret twice initial = advance (advance initial) := rfl

#print axioms staged
#print axioms first
#print axioms second
#print axioms separated
#print axioms accepts
#print axioms equivalent
#print axioms two_steps
end Direct
