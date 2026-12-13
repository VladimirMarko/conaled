# Open substitution in the categorical compiler

[Experiment #912](https://github.com/VladimirMarko/conaled/issues/912)
asks whether a context extension can expose variables by projection
and pairing while retaining the compiler's actual binding behavior.
For the [first-order syntax](../../../FirstOrder.lean) the answer is yes,
with equality of terms before compilation. Keep the existing syntax and
use either interface for context changes.

## Follow a change through a binder

A substitution `s : Sub P Γ Δ` gives each variable of Γ a term over Δ.
It takes an environment for Δ back to one for Γ. To replace variables
first by s and then by t, use `Sub.comp s t`. At execution time t acts
on the incoming environment first.

The [existing operations](../../../SquareKit/FirstOrderSubstitution.lean)
implement this traversal with typed de Bruijn variables. The new
[context laws](../../../SquareKit/FirstOrderContext.lean) give another
description of the same maps.

* There is one substitution into the empty context. To map into an
  extension, pair a map into the old context with a term of the new
  type. Dropping the last variable and reading the last variable
  recover the two inputs. Conversely `pair_unique` reconstructs any
  map from those projections. Repeating this decomposes arbitrary
  finite substitutions.
* Under let, compose the old substitution with the projection that
  drops the fresh variable. Pair the result with that variable itself.
  `lift_pair` proves equality to the original lift. Renaming is the
  restriction to variable images. The proof of composition moves a
  weakening through substitution and uses the resulting lift equation
  at the binder.
* `subst_ident` and `subst_comp` are propositional equalities of trees.
  The maps use function extensionality. `Sub.pull` calculates all the
  components needed by the earlier evaluation theorem. The resulting
  evaluation and composition equations hold for every interpretation.
  Conversely the [client](../../../Examples/FirstOrderContext.lean)
  compares a variable with a let that returns it. They evaluate alike
  and have different syntax.

## Replay the two orders

Build with `lake build Examples.FirstOrderContext` and pass this to
`lake env lean --stdin` in the project shell.

```lean
import Examples.FirstOrderContext
open FirstOrderCompiler SquareKit.LanguagePacket SquareKit.FirstOrderContext
open FirstOrderCompiler.Term (subst)
def execute (s t : Term.Sub Op one one) :=
  StackMachine.run denote
    ((compile (StackMachine.target Op denote) (subst t (subst s program))).code [])
    (((), 2), ())
#eval (execute shift double).1
#eval (execute double shift).1
#print axioms FirstOrderCompiler.Term.subst_comp
#print axioms staged
```

The program binds the successor and returns the free variable paired
with that successor. At 2 the bytecode returns (5, 6) and (6, 7).
Reading the fresh variable twice would return (6, 6) in the first run.
The capture error would still typecheck. `staged` covers any two changes
on the one-input context and an arbitrary stack tail. Both queried
results use `propext` and `Quot.sound`.

The author supplied primitive meanings, the program and the two one-slot
substitutions. Lean supplies the typed indices, recursion and equality.
The library now handles lifting and evaluation without a per-program
environment agreement proof. The context list fixes the type of each
slot independently of its predecessors. [#870](https://github.com/VladimirMarko/conaled/issues/870)
asks what happens when earlier values govern admission and the selected
payload has a varying type.
