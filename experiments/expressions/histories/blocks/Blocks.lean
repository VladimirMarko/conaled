import Loop
import Applications.Stack.Retain

namespace HistoryBlocks
open Branches HistoryCost HistoryCompiler FirstOrderCompiler StackMachine

inductive Mode where
  | repeatCall
  | remember
  deriving DecidableEq, Repr

def applyBody : Mode → (Bool → Answer) → Runs → Answer
  | .repeatCall => each
  | .remember => cache

theorem effect (m : Mode) (k : Bool → Answer) (ps : Runs) :
    (applyBody m k ps).1 = joinRuns ps (fun b => (k b).1) := by
  cases m
  · exact each_eq _ _
  · exact cache_eq _ _

abbrev Env (n : Nat) := context (ctx n)

/-- A call has a fresh, empty operand stack. The only visible input
is an environment paired with one pure bit. There is no stored closure. -/
inductive Block : Ty → List Ty → Ty → List Ty → Type where
  | straight : Program Op a s b t → Block a s b t
  | get : Fin n → Block (Env n) s .base s
  | retain : Fin n → Block (Env n) s (.prod (Env n) .base) s
  | seq : Block a s b t → Block b t c u → Block a s c u
  | test : Block a s b t → Block a s b t → Block (.prod a .base) s b t
  | loop : Mode → Block (.prod a .base) [] .base [] → Block (.prod a .base) s .base s

def bitOf (p : Runs) := (p.head?.map Prod.snd).getD false

namespace Block
variable {a b c : Ty} {s t u : List Ty} (event : Bool → List Bool)

def straightRun (p : Program Op a s b t) (x : Val Runs a × Stack Runs s) :=
  let y := trace event p x
  (y.1, Bill.mk p.instructions y.2)

def execute : {a b : Ty} → {s t : List Ty} →
    Block a s b t → Val Runs a × Stack Runs s → (Val Runs b × Stack Runs t) × Bill
  | _, _, _, _, .straight p, x => straightRun event p x
  | _, _, s, _, .get i, x => straightRun event (compileCode (args _ i) s) x
  | _, _, s, _, .retain i, x => straightRun event (StackMachine.retain (args _ i) s) x
  | _, _, _, _, .seq p q, x =>
    let y := execute p x
    let z := execute q y.1
    (z.1, y.2.plus z.2)
  | _, _, _, _, .test p q, ((x, g), z) =>
    let y := if bitOf g then execute q (x, z) else execute p (x, z)
    (y.1, (Bill.mk 1 {}).plus y.2)
  | _, _, _, _, .loop m body, ((x, ps), z) =>
    let y := applyBody m (fun b =>
      let r := execute body ((x, singleton b), ())
      (r.1.1, chargeCall r.2)) ps
    ((y.1, z), (Bill.mk 1 {}).plus y.2)

def run (p : Block a s b t) (x : Val Runs a × Stack Runs s) := (p.execute event x).1

theorem straight_eq (p : Program Op a s b t) (x) :
    (straight p).run event x = StackMachine.run (operations event) p x :=
  (trace_eq event p x).1

theorem seq_eq (p : Block a s b t) (q : Block b t c u) (x) :
    (p.seq q).run event x = q.run event (p.run event x) := by
  simp only [run, execute]

theorem test_eq (p q : Block a s b t) (x : Val Runs a) (z : Stack Runs s) (v : Bool) :
    (p.test q).run event ((x, singleton v), z) =
      if v then q.run event (x, z) else p.run event (x, z) := by
  cases v <;> simp only [run, execute] <;> rfl

theorem loop_eq (p : Block (.prod a .base) [] .base []) (m : Mode) (x : Val Runs a)
    (ps : Runs) (z : Stack Runs s) :
    (loop m p).run event ((x, ps), z) =
      (joinRuns ps (fun b => (p.run event ((x, singleton b), ())).1), z) := by
  simp only [run, execute, effect]

end Block
end HistoryBlocks
