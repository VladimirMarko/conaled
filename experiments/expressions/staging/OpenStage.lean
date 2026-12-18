import AdmitStage
import Independent

set_option autoImplicit false
set_option warningAsError true

namespace Staging
open StreamBlocks StreamBlocks.Pull FirstOrderCompiler StackMachine Progress

/-- A straight-line call uses the shared transition once and then continues.
The remaining recursion stays as one ordinary instruction. -/
inductive Driver where
  | loop (n : Nat)
  | next (rest : Driver)
  deriving Repr

def unfoldPrefix (rest : Nat) : Nat → Driver
  | 0 => .loop rest
  | d+1 => .next (unfoldPrefix rest d)

def Driver.run {S A : Type} (p : Producer S A) (s : S) : Driver → List A × S
  | .loop n => Pulls.run p s n
  | .next code =>
    match p s with
    | .inl (v,t) =>
      let r := run p t code
      (v::r.1,r.2)
    | .inr t => run p t code

theorem unfold_eq {S A : Type} (p : Producer S A) (s : S) (rest d : Nat) :
    Driver.run p s (unfoldPrefix rest d) = Pulls.run p s (rest+d) := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    rw [unfoldPrefix,Driver.run,← Nat.add_assoc,Pulls.run]
    cases p s <;> simp [ih]

def driver (n : Nat) (t : Target) (r : Trace) : Driver :=
  match replay (.pulls n) t r with
  | .peel d => unfoldPrefix (n-d) d
  | _ => .loop n

theorem driver_eq {S A : Type} (p : Producer S A) (s : S) (n : Nat) (t : Target)
    (r : Trace) : Driver.run p s (driver n t r) = Pulls.run p s n := by
  have h := valid (.pulls n) t r
  unfold driver
  split
  · rename_i d e
    rw [e] at h
    simp [allowed] at h
    rw [unfold_eq,Nat.sub_add_cancel h.2]
  · rfl

abbrev Position := Private two two
abbrev Machine := V (layout two two)
abbrev Pair := Nat × Nat

structure StreamCode where
  body : Flow Op (context [layout two two]) [] (result two two) []
  schedule : Driver

def stream (k : Pipeline two two) (n : Nat) (t : Target) (r : Trace) : StreamCode :=
  ⟨k.body.emit [],driver n t r⟩

def StreamCode.call (code : StreamCode) (x : Position) : List Pair × Option Machine :=
  let step : Sequence.Step Machine Pair := fun v =>
    unpackAt (layout two two) (code.body.execute denote test (((),v),())).1.1
  Driver.run (sticky step) (some (save x)) code.schedule

theorem stream_eq (k : Pipeline two two) (n : Nat) (t : Target) (r : Trace) (x : Position) :
    (stream k n t r).call x =
      Prod.map id (Option.map save) (Pulls.run (sticky k.tick) (some x) n) := by
  change Driver.run (sticky (generate k).step) (some (save x)) (driver n t r) = _
  rw [driver_eq]
  exact cuts (transition k) (some x) n

abbrev Scalar := Program Op (context [.base]) [] .base []

def invoke (c : Scalar) (x : Nat) : Nat := (run denote c (((),x),())).1

theorem ordinary_eq (f : Fn .base .base) (x : Nat) :
    invoke (compileCode f []) x = applyTo f x := by
  unfold invoke
  rw [compileCode_correct denote f [] ((),x) ()]
  rfl

inductive ReadCode where
  | compute (body : Scalar)
  | table (data : Vector Nat 8)

def specialize (f : Fn .base .base) (t : Target) (r : Trace) : ReadCode :=
  let code := compileCode f []
  match replay .row t r with
  | .materialize => .table (Vector.ofFn fun i => invoke code i.val)
  | _ => .compute code

def ReadCode.call (code : ReadCode) (xs : List (Fin 8)) : List Nat :=
  match code with
  | .compute p => xs.map fun i => invoke p i.val
  | .table v => xs.map v.get

theorem specialize_eq (f : Fn .base .base) (t : Target) (r : Trace) (xs : List (Fin 8)) :
    (specialize f t r).call xs = xs.map (fun i => applyTo f i.val) := by
  unfold specialize
  split <;> simp [ReadCode.call,Vector.get,ordinary_eq]
  exact fun _ _ => rfl

def Driver.nodes : Driver → Nat
  | .loop _ => 1
  | .next c => c.nodes + 1

theorem growth (n : Nat) (t : Target) (r : Trace) :
    (driver n t r).nodes ≤ 1 + t.growth := by
  have e (k d : Nat) : (unfoldPrefix k d).nodes = 1 + d := by
    induction d with
    | zero => rfl
    | succ d ih => rw [unfoldPrefix,Driver.nodes,ih,Nat.add_assoc]
  have h := (bounded (.pulls n) t r).1
  unfold driver
  split
  · rename_i d eq
    rw [eq] at h
    rw [e]
    exact Nat.add_le_add_left h _
  · exact Nat.le_add_right 1 _

/-! Saved traces. No optimizer import or search here. -/
def machine : Target := ⟨true,8,8⟩
def block := sample.base
def fast := stream block 6 machine (.peel 6)
def argument : Position := ⟨(1,0),(0,1),none⟩

theorem checkpoint :
    fast.call argument = ([(2,0)],some (((11,8),(6,4)),(1,10))) := by
  unfold fast
  rw [stream_eq]
  rfl

def cell : Fn .base .base := .prim .add (.pair (.var .here) (.prim .inc (.var .here)))
def cached := specialize cell machine .materialize

private theorem accepted :
    replay (.pulls 6) machine (.peel 6) = .peel 6 ∧
    replay .row machine .materialize = .materialize ∧
    fast.schedule.nodes = 7 := by decide +kernel

private theorem fits :
    extra (replay .row machine .materialize) ≤ machine.growth ∧
    extra (replay .row machine .materialize) ≤ machine.expansion :=
  bounded .row machine .materialize

private theorem driver_size : fast.schedule.nodes ≤ 1 + machine.growth :=
  growth 6 machine (.peel 6)

theorem saved_row : cached.call [3,1,3] = [7,3,7] := by
  unfold cached
  rw [specialize_eq]
  rfl

#eval fast.call argument
#eval cached.call [3,1,3]

end Staging
