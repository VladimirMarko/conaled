import Examples.WordLibrary

namespace BitFrame
open SquareKit.Author

def payload : Word → Word
  | [] => [true]
  | b :: w => false :: b :: payload w

def token (tag : Bool) (w : Word) := tag :: payload w

inductive Phase
  | start
  | first (tag : Bool)
  | next (tag : Bool)
  | second (emit : Bool)
  | skip
  | rest
  | copy

open Phase

def scan : Phase → Word → Option Word
  | start, [] | rest, [] => some []
  | start, tag :: xs => scan (.first tag) xs
  | .first i, false :: _ :: xs => scan (.first i) xs
  | .first i, true :: xs => scan (.next i) xs
  | .next i, j :: xs => scan (.second (i == j)) xs
  | .second e, false :: b :: xs =>
    if e then (scan (.second e) xs).map (b :: ·) else scan (.second e) xs
  | .second _, true :: xs => scan start xs
  | skip, false :: _ :: xs => scan skip xs
  | skip, true :: xs => scan rest xs
  | rest, false :: b :: xs | copy, false :: b :: xs => (scan copy xs).map (b :: ·)
  | rest, true :: xs | copy, true :: xs => scan rest xs
  | _, _ => none

theorem skip_first (i : Bool) (x s : Word) :
    scan (.first i) (payload x ++ s) = scan (.next i) s := by
  induction x with
  | nil => rfl
  | cons b x ih => exact ih

theorem second_chunk (e : Bool) (y s : Word) :
    scan (.second e) (payload y ++ s) =
      (scan start s).map ((if e then y else []) ++ ·) := by
  induction y with
  | nil => cases e <;> cases h : scan start s <;> simp [payload,scan,h]
  | cons b y ih => cases e <;> simp [payload, scan, ih, Function.comp_def]

def Complete (d : Word → Option Word) (u w : Word) :=
  ∀ s, d (u ++ s) = (d s).map (w ++ ·)

theorem pair (i j : Bool) (x y : Word) :
    Complete (scan start) (token i x ++ token j y) (if i == j then y else []) := by
  intro s
  rw [List.append_assoc]
  change scan (.first i) (payload x ++ (token j y ++ s)) = _
  rw [skip_first]
  exact second_chunk (i == j) y s

theorem Complete.app {d : Word → Option Word} {u v a b : Word}
    (h : Complete d u a) (k : Complete d v b) : Complete d (u ++ v) (a ++ b) := by
  intro s
  rw [List.append_assoc,h,k]
  cases d s <;> simp [List.append_assoc]

theorem Complete.result {d : Word → Option Word} {u a : Word}
    (h : Complete d u a) (init : d [] = some []) : d u = some a := by
  simpa [init] using h []

theorem copied (x s : Word) :
    scan copy (payload x ++ s) = (scan rest s).map (x ++ ·) := by
  induction x with
  | nil => cases h : scan rest s <;> simp [payload,scan,h]
  | cons b x ih => simp [payload,scan,ih,Function.comp_def]

theorem single (x : Word) : Complete (scan rest) (payload x) x := by
  intro s
  cases x with
  | nil => exact copied [] s
  | cons b x => exact copied (b :: x) s

theorem header (x s : Word) : scan skip (payload x ++ s) = scan rest s := by
  induction x with
  | nil => rfl
  | cons b x ih => exact ih

theorem bits (x : Word) : (payload x).length = 2 * x.length + 1 := by
  induction x <;> simp [payload, *]; omega

example : scan start (token false []) = none := rfl
example : scan start (token false [true] ++ token false [false]) = some [false] := rfl
example : scan start (token false [true] ++ token true [true] ++ [false]) = none := rfl

end BitFrame
