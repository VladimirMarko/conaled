import Applications.Incremental.Ordered.Direct
import Examples.TransitionCodes
import Mathlib.Algebra.Group.Fin.Basic

/-! Compose rotations and toggles on pairs of states. A second action
allows a later reset to discard the entire previous segment. -/
namespace Examples.DirectTransitions
open Incremental.Ordered Sequences.OrderedSummary

variable {r : Nat}
def atPair (x : BitVec r) (i : Fin r) := x[i.val]
theorem rotated (x : BitVec r) (i j : Fin r) :
    atPair (x.rotateLeft j.val) i = atPair x (i-j) := by
  unfold atPair
  rw [BitVec.getElem_rotateLeft]
  simp only [Nat.mod_eq_of_lt j.isLt]
  split <;> rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, Fin.val_sub]
  · rename_i h
    rw [Nat.mod_eq_of_lt (show (r-j.val+i.val) < r by omega)]
  · rename_i h
    rw [show r-j.val+i.val = i.val-j.val+r by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show i.val-j.val < r by omega)]

variable [NeZero r]
structure Action (r : Nat) where
  move : Fin r
  mask : BitVec r

def Action.read (a : Action r) (s : Fin r × Fin 2) : Fin r × Fin 2 :=
  (s.1-a.move, if atPair a.mask s.1 then s.2+1 else s.2)

def Action.thenDo (a b : Action r) : Action r :=
  ⟨a.move+b.move, a.mask ^^^ b.mask.rotateLeft a.move.val⟩

theorem sequential (a b : Action r) (s : Fin r × Fin 2) :
    (a.thenDo b).read s = b.read (a.read s) := by
  have mm : atPair (a.thenDo b).mask s.1 =
      (atPair a.mask s.1 ^^ atPair b.mask (s.1-a.move)) := by
    rw [← rotated]
    exact BitVec.getElem_xor _
  simp only [Action.read, mm]
  have toggle (x y : Bool) (i : Fin 2) :
      (if (x ^^ y) then i+1 else i) =
      (if y then (if x then i+1 else i)+1 else (if x then i+1 else i)) := by
    revert x y i
    decide
  exact Prod.ext (sub_add_eq_sub_sub s.1 a.move b.move) (toggle (atPair a.mask s.1) (atPair b.mask (s.1-a.move)) s.2)

theorem faithful {a b : Action r} (h : ∀ s, a.read s = b.read s) : a = b := by
  have moves := congrArg Prod.fst (h (0,0))
  simp [Action.read] at moves
  have masks : a.mask = b.mask := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have u := congrArg Prod.snd (h (⟨i,hi⟩,0))
    have inj : Function.Injective (fun t : Bool => if t then (0:Fin 2)+1 else 0) := by
      intro x y
      revert x y
      decide
    exact inj u
  cases a; cases b
  congr

instance : One (Action r) := ⟨⟨0,0⟩⟩
instance : Mul (Action r) := ⟨Action.thenDo⟩

theorem read_one (s : Fin r × Fin 2) : Action.read 1 s = s := by
  change Action.read ⟨0,0⟩ s = s
  simp [Action.read, atPair]

instance : Monoid (Action r) where
  one_mul a := faithful fun s => (sequential 1 a s).trans (congrArg _ (read_one s))
  mul_one a := faithful fun s => (sequential a 1 s).trans (read_one _)
  mul_assoc a b c := faithful fun s => by
    change ((a.thenDo b).thenDo c).read s = (a.thenDo (b.thenDo c)).read s
    simp only [sequential]

open Examples.TransitionCodes Examples.OrderedRecognition Letter
def lamp : Letter → Action r
  | keep => 1
  | advance => ⟨0,1⟩
  | reset => ⟨1,0⟩

private theorem atPair_one (i : Fin r) :
    atPair (1 : BitVec r) i = true ↔ i = 0 := by
  simp [atPair]

theorem step (a : Letter) (s : Fin (r*2)) :
    finProdFinEquiv ((lamp a).read (finProdFinEquiv.symm s)) = (lamps r).next s a := by
  change finProdFinEquiv ((lamp a).read (s.divNat,s.modNat)) = _
  cases a with
  | keep =>
    rw [lamp,read_one]
    exact finProdFinEquiv.apply_symm_apply s
  | reset =>
    simp [lamp,Action.read,atPair,lamps]
  | advance =>
    simp only [lamp,Action.read,sub_zero,atPair_one,lamps]
    split
    · rename_i h
      rw [h]
    · exact finProdFinEquiv.apply_symm_apply s

def applyLamp (a : Action r) (s : Fin (r*2)) :=
  finProdFinEquiv (a.read (finProdFinEquiv.symm s))

theorem lamp_append (s : Fin (r*2)) (l w : List Letter) :
    applyLamp (summary lamp (l++w)) s = applyLamp (summary lamp w) (applyLamp (summary lamp l) s) := by
  rw [summary_append]
  change applyLamp ((summary lamp l).thenDo (summary lamp w)) s = _
  simp [applyLamp,sequential]

theorem lamp_history (s : Fin (r*2)) (w : List Letter) (ps : List (Nat × Letter)) :
    let op := observe lamp (fun a => (lamps r).nullable (applyLamp a s))
    op.observe (op.replay (op.init w) ps) = (lamps r).run s (ps.foldl (substitutions Letter).update w) := by
  apply direct_recognition (lamps r) lamp applyLamp _ _ step
  · intro i
    unfold applyLamp
    rw [read_one,Equiv.apply_symm_apply]
  · intro x y i
    change applyLamp (x.thenDo y) i = _
    simp [applyLamp, sequential]

inductive Count (q : Nat)
  | shift (a : Fin q)
  | write (a : Fin q)

namespace Count

def combine : Count r → Count r → Count r
  | _, .write b => .write b
  | .shift a, .shift b => .shift (a+b)
  | .write a, .shift b => .write (a+b)

instance : Monoid (Count r) where
  one := shift 0
  mul := combine
  one_mul x := by change combine (shift 0) x = x; cases x <;> simp [combine]
  mul_one x := by change combine x (shift 0) = x; cases x <;> simp [combine]
  mul_assoc x y z := by
    change combine (combine x y) z = combine x (combine y z)
    cases x <;> cases y <;> cases z <;> simp [combine,add_assoc]

def apply : Count r → Fin r → Fin r
  | .shift x,s => s+x
  | .write x,_ => x

def count : Letter → Count r
  | keep => .shift 0
  | reset => .write 0
  | advance => .shift 1

theorem action_one (s : Fin r) : apply 1 s = s := add_zero s

theorem action_mul (x y : Count r) (s : Fin r) :
    apply (x*y) s = apply y (apply x s) := by
  change apply (combine x y) s = _
  cases x <;> cases y <;> simp [apply,combine,add_assoc]

theorem counter_append (s : Fin r) (l w : List Letter) :
    apply (summary count (l++w)) s = apply (summary count w) (apply (summary count l) s) := by
  rw [summary_append,action_mul]

theorem counter_history (q : Nat) (s : Fin (q+1)) (w : List Letter) (ps : List (Nat × Letter)) :
    let op := observe count (fun a => (counter q).nullable (apply a s))
    op.observe (op.replay (op.init w) ps) = (counter q).run s (ps.foldl (substitutions Letter).update w) := by
  refine direct_recognition (counter q) count apply action_one action_mul ?_ s w ps
  intro a i
  cases a <;> simp [counter,count,apply]

end Count

open Count

def extend {n m : Nat} (x : Count n) (s : Fin (n+m)) : Fin (n+m) :=
  Fin.addCases (fun i => (Count.apply x i).castAdd m) (Fin.natAdd n) s

theorem padded_history (a b : Nat) (s : Fin ((a+2)+b)) (w : List Letter) (ps : List (Nat × Letter)) :
    let op := observe count (fun z => (padded a b).nullable (extend z s))
    op.observe (op.replay (op.init w) ps) = (padded a b).run s (ps.foldl (substitutions Letter).update w) := by
  refine direct_recognition (padded a b) count (@extend (a+2) b) ?_ ?_ ?_ s w ps
  · intro i
    induction i using Fin.addCases <;> simp [extend,action_one]
  · intro x y i
    induction i using Fin.addCases <;> simp [extend,action_mul]
  · intro l i
    induction i using Fin.addCases <;> cases l <;> simp [extend, count, Count.apply, padded, counter]

theorem toggle_history (s : Fin 2) (w : List Letter) (ps : List (Nat × Letter)) :
    let op := observe count (fun z => toggle.nullable (Count.apply z s))
    op.observe (op.replay (op.init w) ps) = toggle.run s (ps.foldl (substitutions Letter).update w) := by
  refine direct_recognition toggle count Count.apply action_one action_mul ?_ s w ps
  intro a i
  cases a <;> simp [toggle,count,Count.apply]
  revert i
  decide

private theorem order :
    let run := fun w => applyLamp (summary (@lamp 4 _) w) 0
    run [advance,reset] = 7 ∧ run [reset,advance] = 6 := by decide +kernel

end Examples.DirectTransitions
