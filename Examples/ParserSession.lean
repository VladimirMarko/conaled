import Applications.Languages.ParserSession
import Examples.RetainedParserSnapshot

namespace Examples.ParserSession
open LanguageWitnesses LanguageWitnesses.ParserSession SquareKit.FiniteService
open RetainedParserSnapshotExamples (parser selected)

def letters : Parser (Concat (atom true) (atom false)) :=
  .concat (.atom true) (.atom false)

def cut := serve letters (start letters, false) (.feedChunk [true,false] 1)

example : cut.1.unused = [false] ∧ cut.1.status = .exhausted ∧
    cut.1.answer.2.test = false := ⟨rfl,rfl,rfl⟩

example : ¬ Dead cut.2.1 := by
  intro h
  have e : true = false := h [false]
  contradiction

example : (serve letters cut.2 .inspect).1.status = .waiting := rfl

example : (serve letters cut.2 (.feedChunk cut.1.unused 1)).1.answer.2.test = true := rfl

example : (serve letters cut.2 (.feedChunk [true] 1)).1.answer.2.test = false := rfl

example : Dead (start (Parser.zero (α := Bool))) := by
  intro w
  rw [Cursor.correct]
  cases d : (Parser.zero (α := Bool)).parse _ with
  | yes h => exact nomatch h
  | no => rfl

example : (serve parser (start parser,false) (.feedChunk [] 0)).1.answer =
    ⟨[], .yes ⟨[],rfl⟩⟩ := rfl

example : (serve letters (serve letters cut.2 .finish).2 (.feedChunk [false] 1)).1.unused =
    [false] := rfl

theorem retained : (RetainedSnapshot.build letters 1).1.lookup [true] (by decide) =
    cut.2.1.read := snapshot cut.2.1 1 (by decide)

def ambiguous : Parser (fun w : List Bool => atom true w ⊕ atom true w) :=
  .union (.atom true) (.atom true)

example : (feed (start ambiguous) [true]).read = .yes (.inl ⟨rfl⟩) := rfl

example : (start (selected true)).read.test = (start (selected false)).read.test ∧
    (start (selected true)).read ≠ (start (selected false)).read := by
  refine ⟨rfl, ?_⟩
  intro h
  cases h

example (is : List Request) :
    run (replay letters) ([true],false) is = Prod.map id view (run (serve letters) cut.2 is) :=
  histories cut.2 is

example : unfoldAt (replay parser) ∘ view = unfoldAt (serve parser) := behavior _

example : check [false] cut.1.answer = none := rfl

example (w : List Bool) : check ([] ++ w)
    ⟨(feed (start letters) w).prepend [], (feed (start letters) w).read⟩ =
    some (letters.parse w) := checked (start letters) w

example (w : List Bool) (n : Nat) :
    let r := serve letters cut.2 (.feedChunk w n)
    (serve letters r.2 (.feedChunk r.1.unused w.length)).2 =
      (feed cut.2.1 w,false) := resume cut.2.1 w n

example : (feed (start letters) [true,true]).read.test = false := rfl

end Examples.ParserSession
