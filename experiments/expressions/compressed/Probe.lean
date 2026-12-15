import Examples.WordLookup
import Binary
namespace LookupTrial
open SquareKit.Author StackMachine.Wiring Applications.Parallel.PrefixDAG ScopedSharing ScopedSharing.Fast

def bit (a : Bool) : Multiplicative Nat := Multiplicative.ofAdd (if a then 1 else 0)

def load (c : BinaryCode) :=
  let b := build c [] ()
  prepare bit b.1 b.2.1

theorem load_ok (c : BinaryCode) (x y : Word) :
    View.Valid bit (load c x y) (binaryValue Word appendWord c x y) :=
  prepared bit x y c [] ()

theorem fast (k : Nat) (x y : Word) :
    View.Valid bit (load (emitFast k) x y)
      ((ScopedFamily.Plan.mk nested (IterationCost.repeated k)).value appendWord x y) := by
  have h := (executes Word appendWord [] (emitFast k) x y ()).symm.trans
    (ScopedSharing.Fast.run appendWord List.append_assoc k [] x y ())
  exact (Prod.mk.inj h).1 ▸ load_ok _ _ _

def bits (n : Nat) := n.log2+1

def costs (v : View Bool (Multiplicative Nat)) :=
  (v.table.size, v.info.width, v.info.total.toAdd,
    v.table.foldl (fun n row => n + bits row.data.width) 2)

def checkSmall (c : BinaryCode) (x y : Word) : Bool :=
  let v := load c x y
  let text := binaryValue Word appendWord c x y
  let b := build c [] ()
  let ordered := prepare (fun b : Bool => FreeMonoid.of b) b.1 b.2.1 x y
  ordered.info.total.toList == text &&
  v.info.width == text.length && v.info.total.toAdd == text.count true &&
    (List.range (text.length+2)).all fun i => (v.get i).1 == text[i]?

def runSmall (k : Nat) : Bool :=
  [emitFast k, emit false k nested].all fun c =>
    [([],[]),([false],[]),([],[true]),([false],[true]),([true],[false]),
      ([true,true],[true,true]),([true,true],[false,true]),([false],[true,false])].all fun p =>
      checkSmall c p.1 p.2

/-- Reference lengths from the source recurrence, independently of its grouping. -/
def extent (k : Nat) : Nat → Nat
  | 0 => 4
  | n+1 => (k+2)*extent k n + 2

def oracle (k : Nat) : Nat → Nat → Option Bool
  | 0, i => [false,true,false,true][i]?
  | n+1, i =>
    let m := extent k n
    if i ≥ (k+2)*m + 2 then none
    else if i < 2*(m+1) then
      let j := i % (m+1)
      if j = m then some false else oracle k n j
    else oracle k n ((i-2*(m+1)) % m)

def probe (c : BinaryCode) : IO Unit := do
  let made := build c [] ()
  let bind := prepare bit made.1 made.2.1
  let v := bind [false] [true]
  let swap := bind [true] [false]
  let n := extent 16 16
  let m := extent 16 15
  let points := [0,1,m-1,m,m+1,2*m,2*m+1,2*m+2,2^64,n/2,n-1,n,n+1]
  unless v.info.width == n && v.info.total.toAdd == 2 * 18^16 &&
      swap.info.total.toAdd == n - 2 * 18^16 do
    throw (IO.userError "aggregate mismatch")
  let equal := bind [false] [false]
  let blank := bind [] []
  let only := bind [] [true]
  unless equal.info.total.toAdd == 0 && equal.info.width == n &&
      (equal.get 1).1 == some false && (v.get 1).1 == some true &&
      blank.info.width == 0 && blank.get 0 == (none,0) &&
      only.info.width == 2 * 18^16 && (only.get (only.info.width-1)).1 == some true do
    throw (IO.userError "binding mismatch")
  for i in points do
    let expected := oracle 16 16 i
    unless (v.get i).1 == expected && (swap.get i).1 == expected.map (!·) do
      throw (IO.userError s!"lookup mismatch at {i}")
  IO.println s!"{costs v} {points.map fun i => (v.get i).2}"

#eval show IO Unit from do
  unless (List.range 5).all runSmall do throw (IO.userError "small mismatch")
  probe (emitFast 16)
  probe (emit false 16 nested)

end LookupTrial
