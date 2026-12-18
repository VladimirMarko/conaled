import Examples.ProjectEntry

set_option autoImplicit false
set_option warningAsError true

namespace AuthorProject

structure Reply where
  status : UInt32
  stdout : String
  stderr : String
  deriving DecidableEq, Repr

variable {A B : Type}

def response (f : A → String) : Except String A → Reply
  | .ok x => ⟨0,f x ++ "\n",""⟩
  | .error why => ⟨1,"",why ++ "\n"⟩

/-- Pure model of the two IO branches in run, assuming successful writes. -/
def Entry.observe (e : Entry A B) (args : List String) : Reply :=
  response (e.display ∘ e.execute) (e.parse args)

structure Protocol (A : Type) where
  decode : List String → Except String A
  answer : A → String

def Protocol.expected (p : Protocol A) (args : List String) : Reply :=
  response p.answer (p.decode args)

structure Boundary (p : Protocol A) (e : Entry A B) : Prop where
  parse : ∀ args, e.parse args = p.decode args
  render : ∀ a b, e.spec a b → e.display b = p.answer a

theorem Boundary.correct {p : Protocol A} {e : Entry A B} (h : Boundary p e)
    (args : List String) : e.observe args = p.expected args := by
  unfold Entry.observe Protocol.expected
  rw [h.parse]
  cases p.decode args with
  | error => rfl
  | ok x => exact congrArg (fun s => Reply.mk 0 (s ++ "\n") "") (h.render x _ (e.correct x))

variable {p : Protocol A} {e : Entry A B} {args : List String}

theorem Boundary.accepts (h : Boundary p e) {x : A} (ok : p.decode args = .ok x) :
    e.observe args = ⟨0,p.answer x ++ "\n",""⟩ := by
  rw [h.correct, Protocol.expected, ok]
  rfl

theorem Boundary.rejects (h : Boundary p e) {why : String} (bad : p.decode args = .error why) :
    e.observe args = ⟨1,"",why ++ "\n"⟩ := by
  rw [h.correct, Protocol.expected, bad]
  rfl

end AuthorProject
