import ProofTree

/-! Postfix byte stream. A complete member branch records the active names, their
uses and the rules from both leaves to the shared outer context. -/
namespace ReverseMath.Monitor.Restricted.File
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder

abbrev Bytes := List UInt8

inductive Fault where
  | truncated | unsupported | badStack | capture | scope | wrongName
  | badScheme | unbounded | badPremise | badRule | wrongTarget | malformed
  deriving DecidableEq, Repr

def flag (b : Bool) : UInt8 := if b then 1 else 0

/-- 20 is truth. 21 followed by 22 is identity followed by disjunction. -/
def branch (t : Bool) (xs : Bytes) : Bytes :=
  if t then 21 :: 22 :: xs else 20 :: xs

/-- Emit the continuation directly after each subtree. -/
def Plan.emit (b : Bool) : Plan → Bytes → Bytes
  | .identity, xs => 10 :: flag b :: xs
  | .choose x y _ t, xs =>
    11 :: x :: y :: x :: y :: flag t ::
      branch t (branch t (23 :: 24 :: 25 :: y :: 25 :: x :: 26 :: flag b :: xs))
  | .join l r, xs => l.emit b (r.emit b (12 :: xs))

def resolve (x y z : UInt8) : Option Nat :=
  if z = y then some 0 else if z = x then some 1 else none

theorem fresh_names (x y : UInt8) (h : x ≠ y) :
    resolve x y x = some 1 ∧ resolve x y y = some 0 := by simp [resolve, h]

/-- Reconstruction uses these two slots in the innermost premise of generalizeBoth. -/
def names (x y l r : UInt8) : Option Fault :=
  match resolve x y l, resolve x y r with
    | none, _ | _, none => some .scope
    | some 1, some 0 => none
    | _, _ => some .wrongName

theorem names_ok (x y : UInt8) (h : x ≠ y) : names x y x y = none := by
  simp [names, (fresh_names _ _ h).1, (fresh_names _ _ h).2]

/-- All member branches terminate in the same three introductions and weakening.
Read the block after checking both subproofs against the witness. -/
def closeBranch (b : Bool) (x y : UInt8) (xs : Bytes) : Except Fault Bytes :=
  match xs with
  | 23 :: 24 :: 25 :: u :: 25 :: v :: 26 :: a :: tail =>
    if u ≠ y ∨ v ≠ x then .error .wrongName
    else if a ≠ flag b then .error .badScheme else .ok tail
  | _ => .error .badRule

def premises (b : Bool) (x y : UInt8) (w : UInt8) (xs : Bytes) : Except Fault (Bool × Bytes) :=
  match w, xs with
  | 0, 20 :: 20 :: tail => (closeBranch b x y tail).map (false, ·)
  | 1, 21 :: 22 :: 21 :: 22 :: tail => (closeBranch b x y tail).map (true, ·)
  | 0, _ | 1, _ => .error .badPremise
  | 2, _ => .error .unbounded
  | _, _ => .error .unsupported

theorem premises_ok (b t : Bool) (x y : UInt8) (xs : Bytes) :
    premises b x y (flag t)
        (branch t (branch t (23 :: 24 :: 25 :: y :: 25 :: x :: 26 :: flag b :: xs))) =
      .ok (t, xs) := by
  cases t <;> simp [premises, flag, branch, closeBranch, Except.map]

end ReverseMath.Monitor.Restricted.File
