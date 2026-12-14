import Applications.Stack.Machine

namespace DocumentStudy
open FirstOrderCompiler

inductive Op : Ty → Ty → Type
  | clip : Op .base .base
  | cut : Op .base .base
  | paste : Op (.prod .base .base) .base

abbrev Doc := List Bool

def editor : {a b : Ty} → Op a b → Val Doc a → Val Doc b
  | _, _, .clip, d => d.take 1
  | _, _, .cut, d => d.drop 1
  | _, _, .paste, (d,saved) => d ++ saved

abbrev Script := Term Op [.base] .base

def exampleEdit (capture : Bool) : Script :=
  .letE (.prim .clip (.var .here))
    (.letE (.prim .cut (.var (.there .here)))
      (.letE (.prim .clip (.var .here))
        (.prim .paste (.pair
          (.prim .paste (.pair (.var (.there .here))
            (if capture then .var .here else .var (.there (.there .here)))))
          (.var .here)))))

def run (t : Script) (d : Doc) : Doc :=
  (StackMachine.run editor ((compile (StackMachine.target Op editor) t).code [])
    (((),d),())).1

theorem correct (d : Doc) : run (exampleEdit false) d =
    (d.drop 1 ++ d.take 1) ++ (d.drop 1).take 1 :=
  congrArg Prod.fst (StackMachine.compile_correct editor (exampleEdit false) [] ((),d) ())

theorem captured (d : Doc) : run (exampleEdit true) d =
    (d.drop 1 ++ (d.drop 1).take 1) ++ (d.drop 1).take 1 :=
  congrArg Prod.fst (StackMachine.compile_correct editor (exampleEdit true) [] ((),d) ())

theorem agreement (d : Doc) : run (exampleEdit false) d = run (exampleEdit true) d ↔
    d.take 1 = (d.drop 1).take 1 := by
  rw [correct,captured]
  simp

example : run (exampleEdit false) [true,true] = run (exampleEdit true) [true,true] := by
  rw [correct,captured]
  rfl

example : run (exampleEdit false) [true,false] ≠ run (exampleEdit true) [true,false] := by
  rw [correct,captured]
  decide

end DocumentStudy
