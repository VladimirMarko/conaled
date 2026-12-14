import Applications.Stack.MeasuredRealization

/-! A structured branch consumes the second field of the active register.
Both arms start with its first field and the current stack. They have the
same output indices, so the continuation can be written once. -/
namespace StackMachine
open FirstOrderCompiler

inductive Flow (P : Ty → Ty → Type) : Ty → List Ty → Ty → List Ty → Type where
  | block : Program P a s b t → Flow P a s b t
  | note : Bool → Flow P a s a s
  | seq : Flow P a s b t → Flow P b t c u → Flow P a s c u
  | branch : Flow P a s b t → Flow P a s b t → Flow P (.prod a .base) s b t

namespace Flow

structure Log where
  route : List Bool
  marks : List Bool
  cost : Nat
  deriving DecidableEq, Repr

def Log.thenDo (l r : Log) : Log :=
  ⟨l.route ++ r.route, l.marks ++ r.marks, l.cost + r.cost⟩

def Log.turn (b : Bool) (l : Log) : Log := ⟨b :: l.route, l.marks, 1 + l.cost⟩

variable {P : Ty → Ty → Type} {B : Type} {a b c : Ty} {s t u : List Ty}
  (op : {a b : Ty} → P a b → Val B a → Val B b) (test : B → Bool)

def execute {a b : Ty} {s t : List Ty} : Flow P a s b t → Val B a × Stack B s → (Val B b × Stack B t) × Log
  | .block p, x => (run op p x, ⟨[], [], p.instructions⟩)
  | .note m, x => (x, ⟨[], [m], 1⟩)
  | .seq p q, x =>
    let y := execute p x
    let z := execute q y.1
    (z.1, y.2.thenDo z.2)
  | .branch p q, ((x,g),z) =>
    let b := test g
    let y := if b then execute p (x,z) else execute q (x,z)
    (y.1, y.2.turn b)

def size {a b : Ty} {s t : List Ty} : Flow P a s b t → Nat
  | .block p => p.instructions
  | .note _ => 1
  | .seq p q => p.size + q.size
  | .branch p q => 1 + (p.size + q.size)

theorem cost_le (p : Flow P a s b t) (x) : (p.execute op test x).2.cost ≤ p.size := by
  induction p with
  | block | note => exact Nat.le_refl _
  | seq p q ih jh => exact Nat.add_le_add (ih _) (jh _)
  | branch p q ih jh =>
    rcases x with ⟨⟨v,g⟩,z⟩
    simp only [execute, size, Log.turn]
    split
    · exact Nat.add_le_add_left (Nat.le_add_right_of_le (ih _)) _
    · exact Nat.add_le_add_left (Nat.le_add_left_of_le (jh _)) _

theorem share_join (p q : Flow P a s b t) (k : Flow P b t c u) (x) :
    ((branch p q).seq k).execute op test x =
      (branch (p.seq k) (q.seq k)).execute op test x := by
  rcases x with ⟨⟨v,g⟩,z⟩
  simp only [execute, Log.turn, Log.thenDo]
  split <;> simp [Nat.add_assoc]

theorem duplicated_size (p q : Flow P a s b t) (k : Flow P b t c u) :
    (branch (p.seq k) (q.seq k)).size = ((branch p q).seq k).size + k.size := by
  simp only [size]
  omega

end Flow
end StackMachine

namespace StackMachine.Flow
open FirstOrderCompiler
variable {P : Ty → Ty → Type}

def marks {a b : Ty} {s t : List Ty} : Flow P a s b t → List Bool
  | .block _ => []
  | .note m => [m]
  | .seq p q | .branch p q => p.marks ++ q.marks

inductive Step where
  | block (instructions : Nat)
  | mark (bit : Bool)
  | test
  | alternative
  | join
  deriving Repr, DecidableEq

def listing {a b : Ty} {s t : List Ty} : Flow P a s b t → List Step
  | .block p => [.block p.instructions]
  | .note m => [.mark m]
  | .seq p q => p.listing ++ q.listing
  | .branch p q => [.test] ++ p.listing ++ [.alternative] ++ q.listing ++ [.join]

end StackMachine.Flow
