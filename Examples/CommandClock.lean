import Applications.Stack.CommandDriver
import Applications.Progress.Sequence

namespace CommandClock
open CommandDriver FirstOrderCompiler StreamBlocks SquareKit.FiniteService
open Progress.Sequence (Cursor pair)

def counter (p : Nat) : Progress.Sequence.Step Nat Nat := fun n =>
  if n % p = 0 then .inl (some (n,n+1)) else .inr (n+1)

abbrev State := Cursor Nat Nat Nat
abbrev Event := Nat × Nat × Nat

/-- Total counters never take the halt branch. Each bit requests one pull. -/
def source (p q : Nat) : Step State Bool Event := fun z _ =>
  match pair (counter p) (counter q) z with
  | .inl (some ((x,y),t)) => ((1,x,y),t)
  | .inr t => ((0,0,0),t)
  | .inl none => ((2,0,0),z)

abbrev Record := Ty.prod .base (.prod .base (.prod .base .base))
abbrev Payload := Ty.prod .base (.prod .base .base)

def pack : State → Val Nat Record
  | ⟨x,y,none⟩ => (x,y,0,0)
  | ⟨x,y,some a⟩ => (x,y,1,a)

def body (p q : Nat) : Block Op [.base,Record] (.prod Payload Record) :=
  let s := state Record
  let x := Term.fst s
  let y := Term.fst (.snd s)
  let flag := Term.fst (.snd (.snd s))
  let saved := Term.snd (.snd (.snd s))
  let give := fun (ok a b l r held value : Reg Record) =>
    Block.give (.pair (.pair ok (.pair a b)) (.pair l (.pair r (.pair held value))))
  let quiet := give (lit 0) (lit 0) (lit 0)
  let l := Term.prim Op.inc x
  let r := Term.prim Op.inc y
  .branch flag
    (.branch (.prim (.rem q) y)
      (quiet x r flag saved)
      (give (lit 1) saved y x r (lit 0) (lit 0)))
    (.branch (.prim (.rem p) x)
      (quiet l y (lit 0) (lit 0))
      (quiet l y (lit 1) x))

theorem simulation (p q : Nat) :
    Square (source p q) (build (body p q)) pack := by
  rintro ⟨x,y,_|a⟩ b
  · by_cases h : x % p = 0 <;>
      simp [build, machine_eq, body, Block.eval, eval, scalar, test, source,
        counter, pair, pack, state, lookup, lit, h]
  · by_cases h : y % q = 0 <;>
      simp [build, machine_eq, body, Block.eval, eval, scalar, test, source,
        counter, pair, pack, state, lookup, lit, h]

inductive Ask where
  | pull (n : Nat)
  | close

def schedule : Plan Ask Bool
  | _, .close => ([],true,true)
  | true, _ => ([],true,true)
  | false, .pull n => (List.replicate n false,false,false)

def outputs {S : Type} (_ : S) (es : List Event) (closed : Bool) :=
  (es.filterMap (fun e => if e.1 = 1 then some e.2 else none),closed)

theorem service (p q : Nat) :
    Square (reference schedule (source p q) outputs)
      (driver schedule (build (body p q)) outputs) (Prod.map pack id) :=
  lower schedule (simulation p q) _ _ (fun _ => rfl)

theorem requests (p q : Nat) (s : State × Bool) (is : List Ask) :
    run (driver schedule (build (body p q)) outputs) (Prod.map pack id s) is =
      Prod.map id (Prod.map pack id) (run (reference schedule (source p q) outputs) s is) :=
  cuts (service p q) s is

def demo := driver schedule (build (body 2 3)) outputs

example : (demo ((0,0,0,0),false) (.pull 6)).2 = ((3,3,1,2),false) := rfl

example : (run demo ((0,0,0,0),false) [.pull 6,.pull 0,.pull 1,.close,.pull 2]).1 =
    [([(0,0)],false),([],false),([(2,3)],false),([],true),([],true)] := rfl

end CommandClock
