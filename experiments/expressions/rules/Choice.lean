import Derive

namespace Capability
open AuthorText SquareKit.Author

open Lean AuthorSource in
run_cmd do
  let check := fun (name head : Name) (args : List Name) => do
    let some info := (← getEnv).find? name | throwError "missing declaration {name}"
    let some body := info.value? true | throwError "no body for {name}"
    let g := (head :: args).map (fun n => (n.toString,n))
    let t := args.foldl (fun e n => AuthorSource.Term.app e (.ref n.toString)) (.ref head.toString)
    unless matchesTerm g t body do throwError "unexpected selection {name}"
  check ``picked ``selected [``user_threeC]
  check ``by_author ``from_rules [``user_askThree,``user_lawThree]
  check ``automatic_two ``run_derived [``user_askTwo,``user_lawTwo]
end Capability
