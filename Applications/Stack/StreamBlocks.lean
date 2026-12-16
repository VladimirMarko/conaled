import Applications.Stack.Flow
import Applications.Stack.Retain
import SquareKit.ReactiveCompiler

set_option autoImplicit false
set_option warningAsError true

namespace StreamBlocks
open FirstOrderCompiler StackMachine
variable {P : Ty → Ty → Type} {B : Type} {Γ : Ctx} {a b s : Ty}

structure Clock (P : Ty → Ty → Type) (a b s : Ty) where
  seed : Program P .unit [] s []
  body : Program P (context [a,s]) [] (.prod b s) []

def clock (x : Term P [] s) (y : Term P [a,s] (.prod b s)) : Clock P a b s :=
  ⟨compileCode x [], compileCode y []⟩

variable (op : {a b : Ty} → P a b → Val B a → Val B b)

def Clock.realize (k : Clock P a b s) :
    Progress.Feedback.Initialized (Val B a) (Val B b) (Val B s) where
  initial := (run op k.seed ((),())).1
  step := fun (x,state) => (run op k.body ((((),state),x),())).1

theorem clock_correct (x : Term P [] s) (y : Term P [a,s] (.prod b s)) :
    (clock x y).realize op = ReactiveCompiler.source op x y := by
  have h := compileCode_correct op x [] () ()
  have g := fun w v => compileCode_correct op y [] (((),w),v) ()
  simp only [clock, Clock.realize, h, g, ReactiveCompiler.source]

inductive Block (P : Ty → Ty → Type) : Ctx → Ty → Type where
  | give {Γ : Ctx} {b : Ty} : Term P Γ b → Block P Γ b
  | bind {Γ : Ctx} {a b : Ty} : Term P Γ a → Block P (a :: Γ) b → Block P Γ b
  | branch {Γ : Ctx} {b : Ty} : Term P Γ .base → Block P Γ b → Block P Γ b → Block P Γ b

namespace Block

variable (test : B → Bool)

def eval : {G : Ctx} → Block P G b → Val B (context G) → Val B b
  | _, .give x, ρ => FirstOrderCompiler.eval op x ρ
  | _, .bind x f, ρ => eval f (ρ, FirstOrderCompiler.eval op x ρ)
  | _, .branch x f g, ρ =>
    if test (FirstOrderCompiler.eval op x ρ) then eval f ρ else eval g ρ

def emit (tail : List Ty) : {G : Ctx} → Block P G b → Flow P (context G) tail b tail
  | _, .give x => .block (compileCode x tail)
  | _, .bind x f => .seq (.block (retain x tail)) (emit tail f)
  | _, .branch x f g => .seq (.block (retain x tail)) (.branch (emit tail f) (emit tail g))

def trace (tail : List Ty) : {G : Ctx} → Block P G b → Val B (context G) → Flow.Log
  | _, .give x, _ => ⟨[],[],(compileCode x tail).instructions⟩
  | _, .bind x f, ρ => Flow.Log.thenDo ⟨[],[],(retain x tail).instructions⟩
      (trace tail f (ρ,FirstOrderCompiler.eval op x ρ))
  | _, .branch x f g, ρ =>
    let v := test (FirstOrderCompiler.eval op x ρ)
    Flow.Log.thenDo ⟨[],[],(retain x tail).instructions⟩
      ((if v then trace tail f ρ else trace tail g ρ).turn v)

theorem sound {t : List Ty} (f : Block P Γ b) (ρ : Val B (context Γ)) (z : Stack B t) :
    (f.emit t).execute op test (ρ,z) = ((f.eval op test ρ,z),f.trace op test t ρ) := by
  induction f with
  | give => simp only [emit, Flow.execute, compileCode_correct, eval, trace]
  | bind _ _ ih => simp only [emit, Flow.execute, run_retain, ih, eval, trace]
  | branch _ _ _ ih jh =>
    simp only [emit, Flow.execute, run_retain, ih, jh, eval, trace]
    split <;> rfl

end Block
end StreamBlocks
