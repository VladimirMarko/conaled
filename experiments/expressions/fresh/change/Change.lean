import Request

namespace FirstOne
open Starter

def answer (x y : Word) : Word :=
  let w := x ++ y
  let a := w.takeWhile Bool.not
  match w.dropWhile Bool.not with
  | [] => w ++ x
  | [_] => a ++ y
  | _::h::t => t ++ a ++ [h] ++ x

theorem view (w : Word) :
    (∃ n, w = List.replicate n false) ∨
    ∃ n b, w = List.replicate n false ++ true :: b := by
  induction w with
  | nil => exact .inl ⟨0,rfl⟩
  | cons c w ih =>
    cases c with
    | true => exact .inr ⟨0,w,rfl⟩
    | false =>
      rcases ih with ⟨n,rfl⟩|⟨n,b,rfl⟩
      · exact .inl ⟨n+1,rfl⟩
      · exact .inr ⟨n+1,b,rfl⟩

theorem named (x y : Word) (n : Nat) (b : Word)
    (eq : x ++ y = List.replicate n false ++ true :: b) :
    answer x y = match b with
      | [] => List.replicate n false ++ y
      | h::t => t ++ List.replicate n false ++ [h] ++ x := by
  have split : (List.replicate n false ++ true :: b).takeWhile Bool.not = List.replicate n false ∧
      (List.replicate n false ++ true :: b).dropWhile Bool.not = true :: b := by
    clear eq
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ _ ih => exact ⟨congrArg (false :: ·) ih.1, ih.2⟩
  unfold answer
  simp only [eq, split.1, split.2]
  cases b <;> rfl

theorem absent (x y : Word) (n : Nat) (eq : x ++ y = List.replicate n false) :
    answer x y = (x ++ y) ++ x := by
  have drop : (List.replicate n false).dropWhile Bool.not = [] := by
    clear eq
    induction n with
    | zero => rfl
    | succ _ ih => exact ih
  unfold answer
  simp only [eq, drop]

private theorem separated : answer [false,true] [true,false] = [false,false,true,false,true] := rfl
private theorem noneFound : answer [false] [false,false] = [false,false,false,false] := rfl
end FirstOne
