import Boundary
import Examples.ProjectWords

set_option autoImplicit false
set_option warningAsError true

namespace WordCommand
open AuthorProject SquareKit.Author
abbrev Input := Word × Word

def bits : List Char → Option Word
  | [] => some []
  | '0' :: cs => (bits cs).map (false :: ·)
  | '1' :: cs => (bits cs).map (true :: ·)
  | _ => none

def token (s : String) : Option Word :=
  if s = "-" then some [] else if s = "" then none else bits s.toList

def grammar : List String → Except String Input
  | [x,y] =>
    match token x, token y with
    | some a, some b => .ok (a,b)
    | _, _ => .error "expected bit words"
  | _ => .error "expected two bit words"

private theorem decode (s : String) : ScopedWords.parseWord s = token s := by
  have aux (xs : List Char) :
      xs.mapM (fun c => match c with
        | '0' => some false
        | '1' => some true
        | _ => none) = bits xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : x = '0'
      · subst x; simp [List.mapM_cons, bits, ih]; cases bits xs <;> rfl
      by_cases g : x = '1'
      · subst x; simp [List.mapM_cons, bits, ih]; cases bits xs <;> rfl
      simp [List.mapM_cons, bits, h, g]
  simp [ScopedWords.parseWord,token]
  split <;> first | rfl | split <;> first | rfl | exact aux _

theorem parsed (args : List String) : ScopedWords.parsePair args = grammar args := by
  match args with
  | [] | [_] | _ :: _ :: _ :: _ => rfl
  | [x,y] => simp [ScopedWords.parsePair,grammar,decode]; rfl

def concatenate (w : Input) := w.1 ++ w.2
def ExactWord (w : Input) (z : Word) : Prop := z = w.1 ++ w.2
theorem concatenate_correct (w : Input) : ExactWord w (concatenate w) := rfl

def preview : Word → String
  | [] => "-"
  | false :: _ => "0"
  | true :: _ => "1"

def ordinary : Entry Input Word :=
  ⟨concatenate,ExactWord,concatenate_correct,ScopedWords.parsePair,preview⟩

def first : Protocol Input where
  decode := grammar
  answer w := match (w.1 ++ w.2).head? with
    | none => "-"
    | some b => if b then "1" else "0"

theorem preview_eq (w : Word) :
    preview w = match w.head? with
      | none => "-"
      | some b => if b then "1" else "0" := by
  match w with
  | [] | true :: _ | false :: _ => rfl

theorem ordinary_checked : Boundary first ordinary where
  parse := parsed
  render w z h := by
    change z = w.1 ++ w.2 at h
    exact (congrArg preview h).trans (preview_eq _)

end WordCommand
