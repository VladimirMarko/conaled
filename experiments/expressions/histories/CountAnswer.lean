import FamilyAnswer
import ReadbackCost

/-! A constant leaf value permits factorization through the number of successes. -/
namespace HistoryFamily
open Histories Branches AuthorText SquareKit.Author
variable (A : Algebra) (k : user_K A.R)

def ByCount : Prop :=
  ∀ x y, (successes x).length = (successes y).length → evalTree A k x = evalTree A k y

def copies (a : A.R) : Nat → A.R
  | 0 => A.zero
  | n+1 => A.join a (copies a n)

theorem fold_copies (c : ∀ b w, k b w = k false []) (xs : Runs) :
    evalTree A k (rebuild xs) = copies A (k false []) xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [rebuild,evalTree,evalTree,c x.2 x.1,ih,List.length_cons,copies]

theorem count_iff :
    ByCount A k ↔ OnAnswers A k ∧ ∀ b w, k b w = k false [] := by
  constructor
  · intro h
    exact ⟨(factors_iff A k).mp (fun x y e => h x y (congrArg List.length e)),
      fun b w => h (.leaf b w) (.leaf false []) rfl⟩
  · rintro ⟨laws,c⟩ x y e
    rw [← eval_rebuild A k laws x,← eval_rebuild A k laws y,
      fold_copies A k c,fold_copies A k c,e]

theorem count_all_iff : (∀ k, ByCount A k) ↔ Subsingleton A.R := by
  constructor
  · intro h
    exact ⟨fun x y => ((count_iff A _).mp (h (three A y x x))).2 true []⟩
  · exact fun h _ _ _ _ => h.elim _ _

def cardinality : Algebra := ⟨Nat,0,Nat.add⟩
def one : user_K cardinality.R := fun _ _ => (1 : Nat)

theorem card_laws : Laws cardinality :=
  ⟨{left_id := Nat.zero_add, right_id := Nat.add_zero},⟨Nat.add_assoc⟩⟩

theorem count_tree (x : Tree) : evalTree cardinality one x = (successes x).length := by
  induction x with
  | dead | leaf => rfl
  | fork x y ih jh =>
    rw [evalTree,ih,jh,successes,List.length_append]
    rfl

def repeated : Nat → Tree
  | 0 => .leaf false []
  | n+1 => .fork (repeated n) (repeated n)

def sharedCount : Nat → Nat
  | 0 => 1
  | n+1 =>
    let c := sharedCount n
    c + c

theorem share (n : Nat) :
    evalTree cardinality one (repeated n) = sharedCount n ∧ sharedCount n = 2^n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [repeated,evalTree,ih.1,sharedCount,ih.2,pow_succ,Nat.mul_two]
    exact ⟨rfl,rfl⟩

example : sharedCount 10 = 1024 := by decide +kernel

/-- Specialize the family to the same continuation that ignores its
input bit at every bind in the earlier cost example. -/
def ignoreChoice : Nat → Family
  | 0 => fun A => user_val A.R false
  | n+1 => fun A => user_letIn A.R
      (user_either A.R A.join (user_val A.R false) (user_val A.R true))
      (fun _ => ignoreChoice n A)

theorem ignore_built (n : Nat) : Built (ignoreChoice n) := by
  induction n with
  | zero => exact .val false
  | succ n ih =>
    exact Built.seq (f := fun _ => ignoreChoice n)
      (Built.alt (.val false) (.val true)) (fun _ => ih)

theorem ignore_ordered (d : Nat) (v : Fin n → Bool) :
    ignoreChoice d ordered = encode (HistoryReadback.many d) v := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    simp only [ignoreChoice,HistoryReadback.many,encode]
    have e : (fun _ : Bool => ignoreChoice d ordered) =
        (fun b => encode (HistoryReadback.many d) (extend v b)) := funext fun b => ih (extend v b)
    rw [e]
    rfl

theorem ignore_tree (d : Nat) : observe (ignoreChoice d) = repeated d := by
  induction d with
  | zero => rfl
  | succ d ih => exact congrArg₂ Tree.fork ih ih

theorem ignore_count (d : Nat) (s t : Word → Word) (w : Word) :
    ignoreChoice d cardinality s t one w = sharedCount d := by
  rw [← recover (uniform (ignore_built d)),ignore_tree]
  exact (share d).1

end HistoryFamily
