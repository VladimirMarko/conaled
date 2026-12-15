# Author interface assessment for #1030

**Keep ordinary compilation independent.** Add a way for the family client to
use a named handler and its preservation theorem alongside the existing recipe
reader. The strongest evidence is a working ordinary author file. With the
exports at `76fcc53f6b241d6238974287931903df8f1859c7` it defines an iteration,
proves full naturality for every iteration tree, packages the proof with the
operation and applies it to the actual binary code and word interpretations.
No new term form, induction principle or host proof of the author's law was
needed.

## What checked

I adapted `experiments/expressions/scope/words.forms` in private. Count the
leaves of a source tree and apply the body that many times, starting from
`f s s`. In `Examples/FreeAlgebraLibrary.lean` lines 13–19, `foldTree` can
target endofunctions. Each leaf denotes the body and a fork composes the
left function followed by the right. Use `branching` with motive

```text
∀ i, k (iter n A b i) = iter n B c (k i)
```

The right induction hypothesis applies to the **output** of the left
iteration. Congruence under the right target function then uses the left
hypothesis. A claim fixed at the initial seed would lose this step. The
binary and seed laws identify the initial values. Two leaves gave the
expected recipe `.body (.body (.pair .seed .seed))`. A second ordinary
replay mapped red leaves to identity and blue leaves to the body, using
`bitcases` in the induction base. It checked zero and two steps for arbitrary
carriers, operations, seeds and bodies. The count is encoded as a tree,
without a natural number iterator.

The polymorphic type must be `Large`. Replacing it with `Small` failed with
the expected `Type 1` mismatch. The resulting law is a proposition. These
forms worked with `Examples/EvidenceLibrary.lean` lines 3–7.

```text
(def H () Large (all ((A Small) (f (Op A)) (s A) (b (Endo A))) A))
(def certified () (WithProof H Natural) (certify H Natural (handle steps) (law steps)))
(def active () H (valueOf H Natural certified))
(prove activeLaw () (Natural active) (reason H Natural certified))
```

The installed blue branch calls `active`. Its compatibility proof applies
`activeLaw` with map `binaryValue Word appendWord · x y`. The related children
give the seed equation and the body equation at every fresh value and its
image. Binary preservation reduces by conversion. The existing `transfer`
and `executes` (`Examples/ScopeLibrary.lean` lines 30–51) prove
`run e k x y z = withTail k z (direct e x y)` for **every** authored term,
word pair, tail shape and saved stack. This route uses no recipe.
A separate Lean probe applied `(recovery user_active).mpr user_activeLaw`
from `family/Expansion.lean` to the installed blue branch on arbitrary
children. Recovery also checked at a variable tree using `user_law n`.

## Where the interface ends

The unchanged family driver rejected the first replay with
`action/blue expected seed, body, pair or helper argument`. This came
after the structural check in `family/ReadPlan.lean` lines 125–132.
`collect` keeps definitions alone and `recipe` inspects syntax. Ordinary
`use` resolves in `SquareKit.Author` through `Examples.ExpressionLibrary`
(`scripts/forms.py`, `translate`). It does not expose `ScopedFamily.Recipe`
or `recovery`. The missing connection is between selection and the installed
proof. Host application of the existing theorem suffices for this trial.
To make quotation itself author-visible, expose the small recipe carrier,
its constructors and evaluation through monomorphic library names. Then
the author can specialize naturality to evaluation directly.

Keep the independent tree reader and freeze the blue wiring to the selected
handler on exactly the seed and fresh-slot function. Check a resolved
reference to its law in an explicit declaration or certificate. Apply
recovery and use the resulting equation **in** the bind case of
`family/Client.lean` before `Recipe.related`. The current line 62 relies on
conversion and bypasses `local_action`. A closed count can hide that
dependency. Test an abstract count or handler, then replace the proof
reference with an equal-typed alias in the translation alone. Execution may
still agree. Structural checking of explicit bodies should reject the swap
(`correspondence/Source.lean`, `Reflects.unique` and `testEntry`).
`materialize/Receipt.lean` checks a different selection. It supplies no
receipt for this new route.

## Effort and limits

The first replay added 44 lines and 2,476 bytes for the operation, law,
induction, packaging and selection. The complete file with transfer was
152 lines and 9,042 bytes, emitting 49,486 bytes. The finite grammar
derives preservation automatically within its fragment. The extra work
here buys reuse across counts and programs. Repeating the entire transfer
argument per file would obscure that benefit. Tree occurrences can duplicate
composition work and repeating a duplicating body can expand code again.
Measure those stages separately before drawing cost conclusions.

I used the shared brief, issue, pinned project and earlier examples, with
no access to companion assessments. Private checks used Lean 4.35.0,
ordinary explicit replay, isolated driver modules and existing project
imports. The positive probes reported only `propext` and `Quot.sound` for
the checked execution and recovery theorems. Unused binder warnings remained.
I did not run an exhaustive audit, measure timing, implement independent
selection or test the proposed proof swap. This is a feasibility probe
with prior examples in view, outside a blinded author trial.
