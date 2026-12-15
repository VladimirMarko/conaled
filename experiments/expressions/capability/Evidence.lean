import Lower
import Source

namespace Capability
open AuthorText SquareKit.Author

/-- Check the exact specialization of the authored law for both profiles below. -/
theorem accept (S : Type) (n : S → Nat) (h : Handler n) (law : user_Natural S n h) :
    Law h := law

theorem constant : Law (n := user_zero) user_active :=
  accept user_I user_zero user_active user_activeLaw

theorem unary : Law (n := user_profile) user_taggedHandler :=
  accept Letter user_profile user_taggedHandler user_taggedHandlerLaw

open Lean AuthorSource in
run_cmd do
  let check := fun (name symbol arity handler proof : Name) => do
    let some info := (← getEnv).find? name | throwError "missing specialization"
    let some value := info.value? true | throwError "missing proof"
    let g := [("accept", ``accept), ("symbol", symbol), ("arity", arity),
      ("handler", handler), ("proof", proof)]
    let expression := ["symbol", "arity", "handler", "proof"].foldl
      (fun t x => AuthorSource.Term.app t (.ref x)) (.ref "accept")
    unless matchesTerm g expression value do throwError "unexpected law application {name}"
  check ``constant ``user_I ``user_zero ``user_active ``user_activeLaw
  check ``unary ``Letter ``user_profile ``user_taggedHandler ``user_taggedHandlerLaw

end Capability
