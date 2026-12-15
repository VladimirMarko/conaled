import Steps

namespace SingleDraw
open FirstOrderCompiler SquareKit.Author

def three (P : Option Bool → Sort u) (a : P none) (b : P (some false)) (c : P (some true)) :
    ∀ s, P s
  | none => a
  | some false => b
  | some true => c

abbrev Handlers (S : Binding) := OpenFold.Action target S
abbrev Args (S : Binding) (g : Ctx) (s : S.Symbol) := OpenFold.ChildrenAt target S g s

def Condition (S : Binding) (a : ActionOn S Command) (b : Handlers S) (s : S.Symbol) :=
  OpenFold.Local compare a b s

def Match (S : Binding) (g : Ctx) (ρ : Store g) (s : S.Symbol)
    (p : Inputs S Command s) (q : Args S g s) :=
  ∀ i, Good g ρ (S.binds s i) (p i) (q i)

abbrev Layout : Ctx := [.base,.base,.base]
abbrev Machine := Term Op Layout Packet

def assemble (S : Binding) (b : Handlers S) (t : Raw S Bool) : Machine :=
  OpenFold.lower target b (fun i => if i then .var (.there .here)
    else .var (.there (.there .here))) t (.var .here)

def evaluate (S : Binding) (a : ActionOn S Command) (t : Raw S Bool) (x y : Word) :=
  meaningOf S Command a Bool (fun i => constant (if i then y else x)) t

abbrev TailState (s : List Ty) := StackMachine.Stack Cell s

def run (c : Machine) (x y w : Word) (s : List Ty) (z : TailState s) :=
  StackMachine.run op ((compile (StackMachine.target Op op) c).code s)
    (((((),some x),some y),some w),z)

def Exact (c : Machine) (p : Command) (x y w : Word) (s : List Ty) (z : TailState s) :=
  run c x y w s z = (pack (p w),z)

theorem execute (S : Binding) (a : ActionOn S Command) (b : Handlers S)
    (h : ∀ s, Condition S a b s) (t : Raw S Bool) (x y w : Word) (s : List Ty) (z : TailState s) :
    Exact (assemble S b t) (evaluate S a t x y) x y w s z := by
  unfold Exact run assemble evaluate
  rw [StackMachine.compile_correct]
  apply congrArg (fun a => (a,z))
  apply OpenFold.transfer compare a b h
  · intro i
    cases i
    · exact ⟨x,rfl,rfl⟩
    · exact ⟨y,rfl,rfl⟩
  · rfl

end SingleDraw
