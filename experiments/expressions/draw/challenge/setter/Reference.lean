import Endpoint

/-! Private observations for the postcard challenge. No client syntax or compiler. -/
namespace PostcardReference
open SingleDraw SquareKit.Author

/-- The two children in source order. The second one runs first. -/
def imprint (body : Word → Command) (source : Command) : Command := fun tape =>
  match source tape with
  | none => none
  | some (v,rest) =>
    match body v rest with
    | none => none
    | some (out,last) => some (v ++ out,last)

/-- Compute the expected observation from the three consumed bits alone. -/
def expected (x y : Word) : Command
  | a :: b :: c :: rest =>
    let label := x ++ [b]
    some (label ++ (label ++ ([c] ++ ([a] ++ y))),rest)
  | _ => none

/-- A second calculation factors the outer save, source and body. -/
def byChildren (x y : Word) : Command
  | [] => none
  | a :: tail =>
    imprint (fun v tape => match tape with
      | [] => none
      | c :: rest => some (v ++ ([c] ++ ([a] ++ y)),rest))
      (fun tape => match tape with
      | [] => none
      | b :: rest => some (x ++ [b],rest)) tail

theorem byChildren_eq (x y t : Word) : byChildren x y t = expected x y t := by
  match t with
  | [] | [_] | [_,_] | _ :: _ :: _ :: _ => rfl

/-- Complete entry observation, including both absent fields upon failure. -/
def reply (r : Request) : Reply :=
  match expected r.left r.right r.tape with
  | none => ((none,none),saved)
  | some (out,tail) => ((some out,some tail),saved)

theorem reply_matches (r : Request) : matchesInput (expected r.left r.right) r (reply r) := by
  unfold matchesInput reply
  cases expected r.left r.right r.tape <;> rfl

/-- An index error reads the inner label instead of the outer saved bit. -/
def captured (x y : Word) : Command
  | _ :: b :: c :: rest =>
    let label := x ++ [b]
    some (label ++ (label ++ ([c] ++ (label ++ y))),rest)
  | _ => none

def visible : Request := ⟨[],[true,false],[false,false,true,true]⟩
def privateProbe : Request := ⟨[true,false],[false,true],[false,true,false,false,true]⟩

theorem visible_result : expected visible.left visible.right visible.tape =
    some ([false,false,true,false,true,false],[true]) := by rfl

theorem visible_agreement : captured visible.left visible.right visible.tape =
    expected visible.left visible.right visible.tape := by rfl

theorem hidden_result : expected privateProbe.left privateProbe.right privateProbe.tape =
    some ([true,false,true,true,false,true,false,false,false,true],[false,true]) := by rfl

theorem hidden_capture : captured privateProbe.left privateProbe.right privateProbe.tape =
    some ([true,false,true,true,false,true,false,true,false,true,false,true],[false,true]) := by rfl

theorem hidden_separates : captured privateProbe.left privateProbe.right privateProbe.tape ≠
    expected privateProbe.left privateProbe.right privateProbe.tape := by decide

theorem short_tapes (x y : Word) (a b : Bool) :
    expected x y [] = none ∧ expected x y [a] = none ∧ expected x y [a,b] = none :=
  ⟨rfl,rfl,rfl⟩

theorem last_bit : expected [] [] [true,false,true] =
    some ([false,false,true,true],[]) := by rfl

end PostcardReference
