import Examples.WordRewireWork
import Applications.Stack.Assembly

/-! The editable source family has two variable gates. Establish the
entire ordered instruction stream of the ordinary compiler. -/
namespace StackMachine.Evolving
open FirstOrderCompiler

theorem execute_append {P : Ty → Ty → Type} {W A : Type} (op : Action P W A)
    (p : Program P a s b t) (q : Program P b t c u) (w : W) (x : Val A a × Stack A s) :
    execute op (p.append q) w x =
      execute op q (execute op p w x).1 (execute op p w x).2 := by
  induction p generalizing w with
  | nil => rfl
  | cons i p ih => rw [Program.append,execute,execute,ih]

end StackMachine.Evolving

namespace StackMachine.Wiring.Incremental.Chain
open Applications.Parallel.PrefixDAG Sparse FirstOrderCompiler SquareKit.Author

def arg (b : Bool) : BinaryCode := if b then firstArg binarySig else secondArg binarySig

def slot (b : Bool) : Nat := if b then 0 else 1

structure Source where
  middle : Nat
  left : Bool
  right : Bool
  last : Bool
  deriving DecidableEq, Repr

def Source.code (d : Source) :=
  Rewire.program d.middle (pairCall (arg d.left) (arg d.right)) d.last

def callOp : Bin (.prod .base .base) .base := .call _ declared

theorem build_pair (c : BinaryCode) (b : Bool) (s : Tail) (z : Stack Nat s) :
    let u := build c (.base :: s) (slot b,z)
    let v := add u.1 u.2.1 (.inl (slot b))
    build (pairCall c (arg b)) s z = (v.1,v.2,mapStack Sum.inl s z) := by
  let q : Program Bin .base (.base :: s) .base s :=
    .cons .pop (.cons (.primitive callOp) .nil)
  have e : build (pairCall c (arg b)) s z =
      Evolving.execute emit (compile (Assembly.build Bin) c q) Wiring.start
        (((),.inl 0,.inl 1),.inl (slot b),mapStack Sum.inl s z) := by
    unfold build
    rw [← Assembly.emit_code]
    cases b <;> rfl
  dsimp only
  rw [e,Assembly.emit_eq,Evolving.execute_append]
  have h := saved c (.base :: s) (slot b,z)
  simp only [build,mapStack,FirstOrderRelations.mapVal] at h
  rw [Prod.ext_iff] at h
  simp only [q,Evolving.execute,Evolving.step,runInstr]
  rw [h.1,h.2]
  rfl

def spine (x y : Bool) : (n : Nat) → Network (n+1)
  | 0 => .push .empty (.input (slot x)) (.input (slot y))
  | n+1 => .push (spine x y n) (.gate (Fin.last n)) (.input 0)

def Source.network (d : Source) : Network (d.middle+2) :=
  .push (spine d.left d.right d.middle) (.gate (Fin.last d.middle)) (.input (slot d.last))

def Source.root (d : Source) : Ref := .inr (d.middle+1)

private theorem build_spine (x y : Bool) (n : Nat) (s : Tail) (z : Stack Nat s) :
    build (Rewire.chain (pairCall (arg x) (arg y)) n) s z =
      (⟨n+1,spine x y n⟩,.inr n,mapStack Sum.inl s z) := by
  induction n generalizing s with
  | zero => cases x <;> cases y <;> rfl
  | succ n ih =>
    rw [Rewire.chain,show firstArg binarySig = arg true from rfl,build_pair]
    rw [ih]
    simp only [add,gate (Nat.lt_succ_self n)]
    rfl

theorem Source.build_eq (d : Source) (s : Tail) (z : Stack Nat s) :
    build d.code s z = (⟨d.middle+2,d.network⟩,d.root,mapStack Sum.inl s z) := by
  change build (pairCall (Rewire.chain (pairCall (arg d.left) (arg d.right)) d.middle)
    (arg d.last)) s z = _
  rw [build_pair]
  rw [build_spine]
  simp only [add,gate (Nat.lt_succ_self d.middle)]
  rfl

def firstGate (x y : Bool) : Gate := ⟨0,.input (slot x),.input (slot y)⟩

def nextGate (i : Nat) (x : Bool) : Gate :=
  ⟨i+1,.gate (Fin.last i),.input (slot x)⟩

def Source.read (d : Source) : Nat → Option Gate
  | 0 => some (firstGate d.left d.right)
  | i+1 => if i < d.middle then some (nextGate i true)
    else if i = d.middle then some (nextGate i d.last) else none

private theorem spine_read (x y : Bool) (n i : Nat) :
    (graph (spine x y n))[i]? =
      if i = 0 then some (firstGate x y)
      else if i ≤ n then some (nextGate (i-1) true) else none := by
  induction n with
  | zero =>
    rw [spine,graph,Array.getElem?_push,size_graph]
    cases i <;> simp [graph,firstGate]
  | succ n ih =>
    rw [spine,graph,Array.getElem?_push,size_graph,ih]
    split
    · subst i; simp; rfl
    · split_ifs <;> first | rfl | omega

theorem Source.read_eq (d : Source) (i : Nat) :
    d.read i = (graph d.network)[i]? := by
  rw [network,graph,Array.getElem?_push,size_graph,spine_read]
  cases i with
  | zero => simp [read]
  | succ i =>
    simp only [read,Nat.succ.injEq,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
    split_ifs <;> subst_vars <;> first | rfl | omega

inductive Patch where
  | first (x y : Bool)
  | last (x : Bool)
  deriving DecidableEq, Repr

def Source.apply (d : Source) : Patch → Source
  | .first x y => {d with left := x,right := y}
  | .last x => {d with last := x}

def Source.rank (d : Source) : Patch → Nat
  | .first .. => 0
  | .last .. => d.middle + 1

def Source.old (d : Source) : Patch → Gate
  | .first .. => firstGate d.left d.right
  | .last .. => nextGate d.middle d.last

theorem Source.old_eq (d : Source) (p : Patch) :
    (graph d.network)[d.rank p]? = some (d.old p) := by
  rw [← read_eq]
  cases p <;> simp [read,rank,old]

theorem Source.same_rank (d : Source) (p : Patch) : (d.apply p).rank p = d.rank p := by
  cases p <;> rfl

theorem Source.change (d : Source) (p : Patch) :
    Change (graph d.network) (graph (d.apply p).network) (d.rank p) := by
  constructor
  · rw [size_graph,size_graph]; cases p <;> rfl
  · rw [size_graph]; cases p <;> simp [rank,apply]
  · intro j ne
    rw [← read_eq,← read_eq]
    cases p <;> cases j <;> simp [read,rank,apply] at ne ⊢ <;> try rfl
    simp_all

end StackMachine.Wiring.Incremental.Chain
