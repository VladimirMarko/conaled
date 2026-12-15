import Framing

namespace BitFrame
open Phase SquareKit.Author FirstOrderCompiler AuthorText Capability MissingPoint

def merge : Option BinaryCode → Option BinaryCode → Option BinaryCode
  | none, b => b
  | a, none => a
  | some a, some b => some (op a b)

def raw (x y : Word) : Option BinaryCode → Word
  | none => []
  | some c => binaryValue Word appendWord c (payload x) (payload y)

theorem raw_merge (x y : Word) (a b : Option BinaryCode) :
    raw x y (merge a b) = raw x y a ++ raw x y b := by
  cases a <;> cases b <;> first | rfl | exact (List.append_nil _).symm

def emitBody (t : user_Term) : Option BinaryCode :=
  fold (n := user_zero) (install user_active) merge (fun _ _ => none)
    (some user_X) (some user_Y) t

def finalCode (t : user_Term) :=
  match emitBody t with
  | none => user_X
  | some b => op user_X b

theorem empty : Complete (scan rest) [] [] := by
  intro s
  rw [List.nil_append]
  cases scan rest s <;> rfl

theorem final_correct (x y : Word) (t : user_Term) :
    scan skip (binaryValue Word appendWord (finalCode t) (payload x) (payload y)) =
      some (user_direct t x y) := by
  have ok : Complete (scan rest) (raw x y (emitBody t)) (user_direct t x y) := by
    apply related (fun c w => Complete (scan rest) (raw x y c) w)
      (n := user_zero) user_active constant merge appendWord (fun _ _ => none) user_blankOps
      _ (fun _ _ _ _ => empty)
      (x := some user_X) (y := some user_Y) (u := x) (v := y)
      (single x) (single y) t
    intro a b u v l r
    rw [raw_merge]
    exact Complete.app l r
  have eq : binaryValue Word appendWord (finalCode t) (payload x) (payload y) =
      payload x ++ raw x y (emitBody t) := by
    unfold finalCode
    cases emitBody t with
    | none => exact (List.append_nil _).symm
    | some _ => rfl
  rw [eq,header]
  exact ok.result rfl

end BitFrame
