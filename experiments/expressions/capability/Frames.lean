import Context

/-! Retain literal append on the target. The caller tags two inputs.
Only complete frames have to compose under decoding. -/
namespace Capability.Frames
open SquareKit.Author FirstOrderCompiler AuthorText MissingPoint

abbrev Stream := List (Bool × Word)

def decode : Stream → Word
  | (i,x) :: (j,_) :: xs =>
    (if i = j then x else []) ++ decode xs
  | _ => []

def Represents (xs : Stream) (w : Word) : Prop :=
  ∀ rest, decode (xs ++ rest) = w ++ decode rest

theorem app {xs ys : Stream} {x y : Word} (l : Represents xs x) (r : Represents ys y) :
    Represents (xs ++ ys) (appendWord x y) := by
  intro rest
  rw [List.append_assoc, l, r, appendWord, List.append_assoc]

def framed (t : user_Term) : BinaryCode :=
  lower (n := user_zero) user_active op (fun _ _ => op user_X user_Y)
    (op user_X user_X) (op user_Y user_Y) t

def leftToken (x : Word) : Stream := [(false,x)]
def rightToken (y : Word) : Stream := [(true,y)]

def Frame (x y : Word) (c : BinaryCode) (w : Word) : Prop :=
  Represents (binaryValue Stream List.append c (leftToken x) (rightToken y)) w

theorem simulation (x y : Word) (t : user_Term) :
    Frame x y (framed t) (user_direct t x y) := by
  unfold framed lower
  rw [exact_install _ constant]
  let a := op user_X user_X
  let b := op user_Y user_Y
  have l : Frame x y a x := fun _ => rfl
  have r : Frame x y b y := fun _ => rfl
  have point : Frame x y (op user_X user_Y) [] := fun _ => rfl
  apply transfer user_language BinaryCode Word (Frame x y)
    (user_action BinaryCode op (fun _ _ => op user_X user_Y) a)
    (user_words x) _ Letter (fun i => byBit BinaryCode i a b) (user_values x y) _ t
  · intro i p q h
    cases i
    · exact app (h user_lhs (user_ignore BinaryCode a) (user_ignore Word x) (fun _ => l))
        (h user_rhs (user_ignore BinaryCode a) (user_ignore Word x) (fun _ => l))
    · exact h user_rhs (user_newSlot BinaryCode (op user_X user_Y))
        (user_newSlot Word []) (fun _ => point)
  · intro i
    cases i
    · exact l
    · exact r

theorem executes (x y : Word) (t : user_Term) (s : Tail) (z : StackMachine.Stack Stream s) :
    Prod.map decode id (binaryRun Stream List.append s (framed t) (leftToken x) (rightToken y) z) =
      (user_direct t x y,z) := by
  rw [SquareKit.Author.executes]
  have h := simulation x y t []
  rw [List.append_nil, show decode [] = [] from rfl, List.append_nil] at h
  exact Prod.ext h rfl

example : decode (leftToken [red] ++ leftToken [red]) ≠
    appendWord (decode (leftToken [red])) (decode (leftToken [red])) := by decide

end Capability.Frames
