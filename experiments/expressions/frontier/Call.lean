import Receipt
open SquareKit.Author
namespace Display

def request (supply : Word → StackOf singleTail) (w : Word) :=
  _root_.AuthorText.user_run _root_.AuthorText.user_example singleTail
    [false] [true] (supply w)

def expected (w : Word) : Word × StackOf singleTail :=
  ([false,true,false,false,true], (w, ()))

theorem through (supply : Word → StackOf singleTail) (w : Word) :
    request supply w = ([false,true,false,false,true], supply w) := by
  obtain ⟨_, _, _, _, run⟩ := _root_.closed
  exact run singleTail [false] [true] (supply w)

theorem criterion (supply : Word → StackOf singleTail) (w : Word) :
    request supply w = expected w ↔ supply w = (w, ()) := by
  rw [through]
  exact ⟨congrArg Prod.snd, fun h => congrArg (Prod.mk [false,true,false,false,true]) h⟩

theorem restricted {I : Type} (supply : Word → StackOf singleTail) (arg : I → Word) :
    (∀ i, request supply (arg i) = expected (arg i)) ↔
      ∀ i, supply (arg i) = (arg i, ()) := forall_congr' (fun i => criterion supply (arg i))

theorem project (supply : Word → StackOf singleTail) (w : Word) :
    (request supply w).1 = [false,true,false,false,true] :=
  congrArg Prod.fst (through supply w)

def fromHelper (f : Word → Word) (w : Word) : StackOf singleTail := (f w, ())
def entry (f : Word → Word) (w : Word) := fromHelper f w

theorem rev_good : request (entry List.reverse) [true,true] = expected [true,true] :=
  (criterion ..).mpr rfl

theorem rev_bad : request (entry List.reverse) [true,false] ≠ expected [true,false] := by
  intro h
  have bad : ([false,true] : Word) = [true,false] := congrArg Prod.fst ((criterion ..).mp h)
  contradiction

theorem harmless (w : Word) :
    request (entry (fun x => x ++ [])) w = expected w :=
  (criterion ..).mpr (congrArg (fun y => (y, ())) (List.append_nil w))

example (x : Word) : same Word x = chain Word x x x (same Word x) (same Word x) := rfl
#print axioms criterion
#print axioms rev_bad
#print axioms harmless
end Display
