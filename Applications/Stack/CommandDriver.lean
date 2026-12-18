import Applications.Stack.StreamBlocks
import SquareKit.FiniteService

/-! A finite request compiles into a closed test, calls of a typed transition
and a return. The caller supplies the protocol and the final observer. -/
namespace CommandDriver
open SquareKit.FiniteService FirstOrderCompiler StreamBlocks

variable {S T I E D O : Type*}

/-- Host protocol selects a finite input word, status and successor closed bit. -/
abbrev Plan (I D : Type*) := Bool → I → List Bool × D × Bool

def reference (plan : Plan I D) (p : Step S Bool E) (read : S → List E → D → O) :
    Step (S × Bool) I O :=
  fun (s,b) i =>
    let (w,d,c) := plan b i
    let (es,t) := run p s w
    (read t es d, t, c)

inductive Code (D : Type*) where
  | ret (d : D) (closed : Bool)
  | call (a : Bool) (next : Code D)
  | check (live stopped : Code D)

def word (d : D) (b : Bool) (w : List Bool) :=
  w.foldr Code.call (.ret d b)

def generate (plan : Plan I D) (i : I) : Code D :=
  let branch := fun b =>
    let (w,d,c) := plan b i
    word d c w
  .check (branch false) (branch true)

def execute (q : Step T Bool E) (read : T → List E → D → O) :
    Code D → T × Bool → List E → O × T × Bool
  | .ret d b, (t,_), es => (read t es.reverse d,t,b)
  | .call a next, (t,b), es =>
    let (e,u) := q t a
    execute q read next (u,b) (e::es)
  | .check live stopped, (t,b), es =>
    if b then execute q read stopped (t,b) es else execute q read live (t,b) es

def driver (plan : Plan I D) (q : Step T Bool E) (read : T → List E → D → O) :
    Step (T × Bool) I O := fun z i => execute q read (generate plan i) z []

theorem word_correct (q : Step T Bool E) (read : T → List E → D → O)
    (d : D) (b : Bool) (w : List Bool) (z : T × Bool) (es : List E) :
    execute q read (word d b w) z es =
      (read (run q z.1 w).2 (es.reverse ++ (run q z.1 w).1) d,(run q z.1 w).2,b) := by
  induction w generalizing z es with
  | nil => simp [word, execute, run]
  | cons a w ih =>
    rw [show word d b (a::w) = .call a (word d b w) from rfl]
    simp [execute, ih, run]

theorem correct (plan : Plan I D) (q : Step T Bool E) (read : T → List E → D → O) :
    driver plan q read = reference plan q read := by
  funext ⟨t,b⟩ i
  cases b <;> simp [driver, generate, execute, word_correct, reference]

/-- Project before execution. The step and observer may each use a smaller
representation if the local obligations hold. -/
theorem lower (plan : Plan I D) {p : Step S Bool E} {q : Step T Bool E}
    {f : S → T} (h : Square p q f) (read : S → List E → D → O)
    (out : T → List E → D → O) (obs : ∀ s, out (f s) = read s) :
    Square (reference plan p read) (driver plan q out) (Prod.map f id) := by
  rw [correct]
  rintro ⟨s,b⟩ i
  simp only [reference, Prod.map, id_eq, cuts h, obs]

/-- The stack interpreter executes the compiled transition on a fresh stack. -/
def machine {P : Ty → Ty → Type} {B : Type} {s e : Ty}
    (op : {a b : Ty} → P a b → Val B a → Val B b) (test : B → Bool)
    (input : Bool → B) (body : Block P [.base,s] (.prod e s)) :
    Step (Val B s) Bool (Val B e) :=
  let code := body.emit []
  fun t a => (code.execute op test ((((),t),input a),())).1.1

theorem machine_eq {P : Ty → Ty → Type} {B : Type} {s e : Ty}
    (op : {a b : Ty} → P a b → Val B a → Val B b) (test : B → Bool)
    (input : Bool → B) (body : Block P [.base,s] (.prod e s))
    (t : Val B s) (a : Bool) :
    machine op test input body t a = body.eval op test (((),t),input a) :=
  by
    have h := Block.sound op test (t := []) body (((),t),input a) ()
    exact congrArg (fun v => v.1.1) h

end CommandDriver

namespace CommandDriver
open FirstOrderCompiler StreamBlocks

inductive Op : Ty → Ty → Type where
  | lit (n : Nat) : Op .unit .base
  | inc : Op .base .base
  | equal (n : Nat) : Op .base .base
  | rem (n : Nat) : Op .base .base

def scalar : {a b : Ty} → Op a b → Val Nat a → Val Nat b
  | _, _, .lit n, _ => n
  | _, _, .inc, n => n+1
  | _, _, .equal n, x => if x = n then 1 else 0
  | _, _, .rem n, x => x % n

def test (x : Nat) := x != 0

abbrev Reg (s : Ty) := Term Op [.base,s] .base

def lit {s : Ty} (n : Nat) : Reg s := .prim (.lit n) .unit

def state (s : Ty) : Term Op [.base,s] s := .var (.there .here)

def build {s e : Ty} (body : Block Op [.base,s] (.prod e s)) :=
  machine scalar test Bool.toNat body

end CommandDriver
