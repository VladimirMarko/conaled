import Install
import Examples.BoundedRecovery

namespace ProbeClient
open Capability BoundedProbe FirstOrderCompiler AuthorText

abbrev shape (_ : Unit) := 0
abbrev Program := Recipe shape

def embed : Interpretation Op (Prim shape)
  | _, _, .point => .prim (.call ()) (.var .here)
  | _, _, .join => .prim .join (.var .here)
  | _, _, .body => .prim .body (.var .here)

def translate (t : BoundedProbe.Code) : Program := Interpretation.translate embed t

variable {A : Type} [Monoid A]
def point : Ops shape A := fun _ _ => 1

theorem translated (a : A) (b : A → A) (t : BoundedProbe.Code) :
    asHandler (translate t) A (· * ·) point a b = eval (ops b) t ((),a) := by
  have e : @Interpretation.pull Op (Prim shape) embed A (meaning (· * ·) point b) = @ops A _ b := by
    funext i j p v
    cases p <;> rfl
  exact (Interpretation.eval_translate embed (meaning (· * ·) point b) t ((),a)).trans
    (congrArg (fun m : Representation.Algebra Op A => eval m t ((),a)) e)

theorem installed [Fintype A] (r : Request) (law : Natural r)
    {n : Nat} (p : BoundedProbe.Code) (hv : discover r n = some p)
    (x y : A) (t : user_Term) (s : SquareKit.Author.Tail) (z : StackMachine.Stack A s) :
    StackMachine.run (Capability.supply (n := shape) (· * ·) point)
      ((compile (StackMachine.target _ (Capability.supply (n := shape) (· * ·) (point (A := A))))
        (Capability.emit (asHandler (translate p)) t)).code s)
      (((), x, y), z) = (localFold (r A) (· * ·) x y t,z) :=
  compiled (translate p) (· * ·) point (r A)
    (fun a b => (translated a b _).trans (sound r law hv A a b)) x y t s z

end ProbeClient

namespace ProbeClient
open BoundedProbe FirstOrderCompiler AuthorText

def request : Request := fun _ _ _ a b => b (a * a)

theorem stable : Natural request := by
  intro _ _ _ _ _ _ f x b c h
  exact (h (x*x)).trans (congrArg c (map_mul f x x))

def hit : { w : BoundedProbe.Word // w.size ≤ 3 } :=
  ⟨.call (.seed (.seed .empty)) .empty,le_rfl⟩

private theorem small_overflow : probe request 2 = none := rfl
theorem found : discover request 3 = some hit.val.emit := rfl

def program := translate hit.val.emit

def action (x y : Cap 4) (s : SquareKit.Author.Tail) (z : StackMachine.Stack (Cap 4) s) :=
  StackMachine.run (Capability.supply (n := shape) (· * ·) point)
    ((compile (StackMachine.target _ (Capability.supply (n := shape) (· * ·) (point (A := Cap 4))))
      (Capability.emit (Capability.asHandler program) user_capture)).code s) (((),x,y),z)

private theorem action_eq (x y : Cap 4) (s : SquareKit.Author.Tail) (z : StackMachine.Stack (Cap 4) s) :
    action x y s z = (Capability.localFold (request (Cap 4)) (· * ·) x y user_capture,z) :=
  installed request stable hit.val.emit found x y user_capture s z

def x₀ := Cap.clip 4 Word.generator
def y₀ := Cap.clip 4 (.call .empty .empty)

def answer := action x₀ y₀ [.base] (y₀,())

private theorem answer_eq : answer = (y₀ * y₀ * (x₀ * x₀),y₀,()) := by decide +kernel
private theorem answer_ne_reversed : answer.1 ≠ x₀ * x₀ * (y₀ * y₀) := by decide +kernel
#eval (show Option {w : Word // w.size ≤ 4} from answer.1).map Subtype.val

end ProbeClient
