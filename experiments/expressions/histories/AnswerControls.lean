import CountAnswer

namespace HistoryFamily
open Histories Branches AuthorText SquareKit.Author

/-- Left projection loses the left unit alone. Right projection is dual. -/
example : Std.Associative bit.join ∧ Std.LawfulRightIdentity bit.join bit.zero ∧
    ¬Laws bit := by
  refine ⟨⟨fun _ _ _ => rfl⟩,{right_id := fun _ => rfl},fun h => ?_⟩
  exact Bool.false_ne_true (h.1.left_id true)

def rightProjection : Algebra := ⟨Bool,false,fun _ y => y⟩

example : Std.Associative rightProjection.join ∧
    Std.LawfulLeftIdentity rightProjection.join rightProjection.zero ∧
    ¬Laws rightProjection := by
  refine ⟨⟨fun _ _ _ => rfl⟩,{left_id := fun _ => rfl},fun h => ?_⟩
  exact Bool.false_ne_true (h.1.right_id true)

def skew : Algebra :=
  ⟨Nat,0,fun x y => if x = 0 then y else if y = 0 then x else x + 2*y⟩

example : Std.LawfulIdentity skew.join skew.zero ∧ ¬Laws skew := by
  refine ⟨{ left_id := fun _ => rfl
            right_id := ?_ },fun h => ?_⟩
  · change ∀ x : Nat, (if x = 0 then 0 else if (0:Nat) = 0 then x else x + 2*0) = x
    intro x; split <;> simp_all
  · exact (by decide : (5 : Nat) ≠ 7) (h.2.assoc (1 : Nat) (1 : Nat) (1 : Nat))

def silent : user_K bit.R := fun _ _ => false

theorem quiet (x : Tree) : evalTree bit silent x = false := by
  induction x with
  | dead | leaf => rfl
  | fork _ _ ih _ => exact ih

example : OnAnswers bit silent :=
  (factors_iff bit silent).mp (fun _ _ _ => (quiet _).trans (quiet _).symm)

example : ByCount cardinality one :=
  (count_iff cardinality one).mpr ⟨on_answers cardinality one card_laws,fun _ _ => rfl⟩

example (s t : Word → Word) (k : user_K cardinality.R) (w : Word) :
    single cardinality s t k w = padded cardinality s t k w :=
  (transfers_iff cardinality).mpr card_laws single padded
    (uniform lost_fork.1) (uniform lost_fork.2.1) (congrArg raw lost_fork.2.2.1) s t k w

def firstBit : Tree := .leaf false []
def secondBit : Tree := .leaf true []

example : successes (.fork .dead secondBit) = successes secondBit ∧
    evalTree bit (fun b _ => b) (.fork .dead secondBit) ≠
      evalTree bit (fun b _ => b) secondBit := ⟨rfl,Bool.false_ne_true⟩

example : successes (.fork secondBit .dead) = successes secondBit ∧
    evalTree rightProjection (fun b _ => b) (.fork secondBit .dead) ≠
      evalTree rightProjection (fun b _ => b) secondBit := ⟨rfl,Bool.false_ne_true⟩

example : let l := Tree.fork (.fork firstBit firstBit) firstBit
          let r := Tree.fork firstBit (.fork firstBit firstBit)
          successes l = successes r ∧
            evalTree skew one l ≠ evalTree skew one r :=
  ⟨rfl,(by decide : (5 : Nat) ≠ 7)⟩

example : (successes (.fork firstBit secondBit)).Perm (successes (.fork secondBit firstBit)) ∧
    evalTree ordered collect (.fork firstBit secondBit) [] ≠
      evalTree ordered collect (.fork secondBit firstBit) [] :=
  ⟨List.Perm.swap _ _ _,by decide +kernel⟩

example : evalTree cardinality one (.fork firstBit firstBit) ≠
    evalTree cardinality one firstBit :=
  (by decide : (2 : Nat) ≠ 1)

def distinguish : user_K cardinality.R :=
  fun b w => if b then (1 : Nat) else 2 * w.length

example : ¬ByCount cardinality distinguish := by
  intro h
  exact (by decide : (1 : Nat) ≠ 0) (h secondBit firstBit rfl)

example : evalTree cardinality distinguish (.leaf false [true]) ≠
    evalTree cardinality distinguish firstBit := (by decide : (2 : Nat) ≠ 0)

example : demo cardinality id id one [] = (2 : Nat) := rfl

end HistoryFamily
