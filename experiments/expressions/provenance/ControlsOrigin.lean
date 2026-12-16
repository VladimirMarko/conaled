import Lean
open Lean
def cached (env : Environment) (n : Name) : Bool :=
  (Meta.auxLemmasExt.getState env).lemmas.toList.any fun (_,v) => v.1 == n
theorem first (i : Nat) : i = i := rfl
theorem second (i : Nat) : i = i := rfl
def foo : {i : Nat // i = i} := ⟨3, first (2+1)⟩
def bar : {i : Nat // i = i} := ⟨3, second (2+1)⟩
macro "manual" : command => do
  let aux := mkIdent `qux._proof_1
  let own := mkIdent `qux
  let a ← `(command| theorem $aux : (2:Nat)+1 = 2+1 := first (2+1))
  let b ← `(command| def $own : {i : Nat // i = i} := ⟨3, $aux⟩)
  return ⟨mkNullNode #[a,b]⟩
manual

run_cmd do
  let env ← getEnv
  let proofAt := fun n => do
    let some body := (← getConstInfo n).value? | throwError "no body"
    let some proof := body.getAppArgs.back? | throwError "no argument"
    pure proof
  for n in [`foo,`bar] do
    unless (← proofAt n) == mkConst `foo._proof_1 do throwError "expected shared proof"
  let some body := (← getConstInfo `foo._proof_1).value? true | throwError "no proof"
  unless body.getAppFn == mkConst `first && cached env `foo._proof_1 do
    throwError "expected cached first proof"
  unless (← proofAt `qux) == mkConst `qux._proof_1 && !cached env `qux._proof_1 do
    throwError "expected explicit theorem"
