import Applications.Stack.FlowRelation
import Applications.Stack.PrimitiveCalls

/-! Allow primitives to extend a store during stack execution. Structural
instructions use the ordinary machine. A store-indexed relation tracks the
interpretation of old handles through each primitive call. -/
namespace StackMachine.Evolving
open FirstOrderCompiler FirstOrderRelations Relational
variable {P : Ty → Ty → Type} {W A B : Type}

abbrev Action (P : Ty → Ty → Type) (W A : Type) :=
  {a b : Ty} → P a b → W → Val A a → W × Val A b

variable (op : Action P W A)

def step (i : Instr P a s b t) (w : W) (x : Val A a × Stack A s) :
    W × Val A b × Stack A t :=
  match i with
  | .primitive p => let v := op p w x.1; (v.1, v.2, x.2)
  | other => (w, runInstr (fun p z => (op p w z).2) other x)

def execute : Program P a s b t → W → Val A a × Stack A s → W × Val A b × Stack A t
  | .nil, w, x => (w,x)
  | .cons i p, w, x =>
    let v := step op i w x
    execute p v.1 v.2

theorem charge (size : W → Nat)
    (add : ∀ {a b} (p : P a b) w x, size (op p w x).1 = size w + 1)
    (p : Program P a s b t) (w : W) (x : Val A a × Stack A s) :
    size (execute op p w x).1 = size w + Traversal.calls p := by
  induction p generalizing w with
  | nil => rfl
  | cons i p ih =>
    rw [execute, ih, Traversal.calls, ← Nat.add_assoc]
    congr 1
    cases i <;> first | rfl | apply add

variable (r : W → A → B → Prop)

def atWorld (w : W) : RelRep := ⟨A,B,r w⟩

theorem weaken {w v : W} (more : ∀ i x, r w i x → r v i x)
    (a : Ty) {x : Val A a} {y : Val B a}
    (h : Related (atWorld r w) a x y) : Related (atWorld r v) a x y := by
  induction a with
  | unit => trivial
  | base => exact more x y h
  | prod a b ih jh => exact ⟨ih h.1,jh h.2⟩

theorem keep {w v : W} (more : ∀ i x, r w i x → r v i x)
    (s : List Ty) {x : Stack A s} {y : Stack B s}
    (h : Flow.Tails (atWorld r w) s x y) : Flow.Tails (atWorld r v) s x y := by
  induction s with
  | nil => trivial
  | cons a s ih => exact ⟨weaken r more a h.1,ih h.2⟩

variable (f : {a b : Ty} → P a b → Val B a → Val B b)

/-- On related operands a primitive preserves every old related pair
and returns a result related in the new store. -/
def Extends : Prop :=
  ∀ {a b} (p : P a b) w x y, Related (atWorld r w) a x y →
    (∀ i z, r w i z → r (op p w x).1 i z) ∧
    Related (atWorld r (op p w x).1) b (op p w x).2 (f p y)

theorem instruction (ok : Extends op r f) (i : Instr P a s b t) (w : W)
    {x y} (h : Flow.States (atWorld r w) a s x y) :
    Flow.States (atWorld r (step op i w x).1) b t (step op i w x).2 (runInstr f i y) := by
  rcases h with ⟨u,v⟩
  cases i with
  | primitive p =>
    obtain ⟨l,k⟩ := ok p w _ _ u
    exact ⟨k,keep r l _ v⟩
  | terminal => exact ⟨trivial,v⟩
  | dup => exact ⟨⟨u,u⟩,v⟩
  | fst => exact ⟨u.1,v⟩
  | snd => exact ⟨u.2,v⟩
  | swap => exact ⟨⟨u.2,u.1⟩,v⟩
  | push => exact ⟨u.1,u.2,v⟩
  | pop => exact ⟨⟨u,v.1⟩,v.2⟩

theorem simulates (ok : Extends op r f) (p : Program P a s b t) (w : W)
    {x y} (h : Flow.States (atWorld r w) a s x y) :
    Flow.States (atWorld r (execute op p w x).1) b t (execute op p w x).2 (run f p y) := by
  induction p generalizing w with
  | nil => exact h
  | cons i p ih => exact ih _ (instruction op r f ok i w h)

end StackMachine.Evolving
