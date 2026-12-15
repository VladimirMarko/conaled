import Starter

namespace TwoPeels
open Starter

abbrev More (V : Type) := Option (Option V)

inductive Term : Type → Type 1 where
  | slot {V} (v : V) : Term V
  | cat {V} (lhs rhs : Term V) : Term V
  | peel {V} (subject empty : Term V) (branch : Term (More V)) : Term V

def push {V} (ρ : V → Word) (b : Bool) (bs : Word) : More V → Word
  | none => [b]
  | some none => bs
  | some (some x) => ρ x

def meaning : {V : Type} → Term V → (V → Word) → Word
  | _, .slot v, ρ => ρ v
  | _, .cat l r, ρ => meaning l ρ ++ meaning r ρ
  | _, .peel s z k, ρ =>
    match meaning s ρ with
    | [] => meaning z ρ
    | b::bs => meaning k (push ρ b bs)

def selected : Term Bool :=
  let y : Term Bool := .slot true
  let outerHead : Term (More Bool) := .slot none
  let outerTail : Term (More Bool) := .slot (some none)
  let oldY : Term (More Bool) := .slot (some (some true))
  let u : Term (More (More Bool)) := .slot (some none)
  let h : Term (More (More Bool)) := .slot (some (some none))
  let k : Term (More (More Bool)) := .slot none
  let old : Term (More (More Bool)) := .slot (some (some (some (some true))))
  let t : Term (More (More Bool)) := .slot (some (some (some none)))
  .peel (.slot false) (.cat y y)
    (.peel outerTail (.cat oldY outerHead)
      (.cat u (.cat h (.cat k (.cat old t)))))

def expected (x y : Word) : Word :=
  match x with
  | [] => y ++ y
  | [h] => y ++ [h]
  | h::k::u => u ++ h::k::(y ++ k::u)

theorem selected_result (x y : Word) :
    meaning selected (fun i => if i then y else x) = expected x y := by
  rcases x with _|⟨_,_|⟨_,_⟩⟩ <;> rfl

private theorem first : expected [false,true] [true] = [false,true,true,true] := rfl
private theorem second : expected [true,false] [true] = [true,false,true,false] := rfl
private theorem empty : expected [] [false,true] = [false,true,false,true] := rfl

end TwoPeels
