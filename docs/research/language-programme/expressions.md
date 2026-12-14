# Can an author define the comparison?

**Yes, over the supplied library. Keep dependent function types,
application and explicit evidence for a further experiment.** Use
ordinary Lean as the baseline. The new result is a proof function
written by an author in the trial language. It can take interpretations,
a relation and its preservation as arguments. The translator has no
command for a model, an interval or a comparison.

This is still a surface for Lean. Lean forms types and checks terms,
and the first experiments import the carriers. The next test is to
change those carriers and construct new data through the library.

## A proof that works at every related input

The [enclosure author](expressions-trial/enclosure.md) wrote
[the programs and proof](../../../experiments/expressions/enclosure.forms)
without seeing a worked solution. Given two programs p and q with
the same result at each rational point, pick a box b containing x.

1. Apply compiler correctness to p. Its output contains p(x).
2. Use agreement at x to transport that membership to q(x).
3. Apply compiler correctness to q and pair the two proofs.

The second step is ordinary substitution along equality. The predicate
being transported is membership in p's output box. The author supplies
that predicate by partially applying `Inside`. The result says that
both boxes contain the **same** answer for every such b and x. There is
no need to pick one distinguished point of the box.

The library supplies [compile_contains](../../../Applications/Intervals/Arithmetic.lean)
specialized to unary terms as `enclose`, and pointwise cancellation.
The author builds x + −x and zero, then applies the new proof. On
[−1,1] the compiled boxes are [−2,2] and [0,0]. Both exact outputs and
their inequality checked. Replacing inequality by equality fails.
A compiler rewriting the first expression to the second would preserve
this enclosure guarantee and change the exact box.

The author then [abstracted over the interpretations](../../../experiments/expressions/parameters.forms).
The general proof takes `denote`, `run`, `rel` and `sound`. It reports
no axiom dependencies. Its concrete application reports `propext`,
`Classical.choice` and `Quot.sound`. The general proof still fixes the
types of programs, boxes and points. The trial library offers `Truth`
for propositions but no type universe export.

## Changing a shared interpretation

In the [finite file](../../../experiments/expressions/finite.forms),
`follow` takes any prefix and composes it with a shared suffix.
Two clients supply identity and shift. Here shift maps start to one
step from start and leaves step alone. In the swap table step adds
two modulo four. The file author defines an observation of compiled
execution at low and low, compares parity and separately asks for
the exact results of interpreting start. The staging theorem proves
agreement of terms for every prefix and program by applying the
[composition law](../../../SquareKit/FirstOrderInterpretation.lean).

The [finite author](expressions-trial/finite.md) doubled the suffix
by composing shift with itself. With the old staging statement and
exact expectations, all three checks failed. The
[repaired file](../../../experiments/expressions/new.forms) proves
the outputs changed from (2,0) to (0,2). The parity comparison at
the initial program still passes in both supplied models. Separation
in swap survives. Two steps and no steps coincide at zero in swap.
The additional syntax equality checks the two-step translation itself.

The author replaced the parameter list on `follow` by an explicit
dependent function type and lambda. Both versions are definitionally
equal as functions. This exercise concerns the parameter shorthand
only. It says nothing about deleting arbitrary elaborator features.

## Replay

Use the project environment from the root.

```bash
lake build Examples.ExpressionLibrary
d=experiments/expressions
scratch=$(mktemp -d)
for name in finite new enclosure parameters; do
  python3 scripts/forms.py emit "$d/$name.forms" > "$scratch/$name.lean"
  python3 scripts/forms.py replay "$d/$name.forms" "$scratch/$name.lean"
done
python3 scripts/forms.py check "$d/parameters.forms" --explicit
lake env lean -EhasSorry -j1 "$d/Direct.lean"
lake env lean -EhasSorry -j1 "$d/Changed.lean"
python3 scripts/test-forms.py
```

Each program is checked separately in the same namespace. The
[brief](expressions-trial/brief.md) gives the grammar. For example,

```text
(use Point Equal same low)
(def keep ((x Point)) Point x)
(prove check () (Equal Point (keep low) low) (same Point low))
```

The [translator](../../../scripts/forms.py) accepts identifiers from
a restricted alphabet and checks name scope. Earlier declarations and
explicitly introduced library names are visible. There is no forward
reference. The definition being written is outside its own scope.
Applications are positional. `all` and `fn` introduce typed binders.
Only an explicit `compute` proof on a theorem with no declaration
parameters asks for `decide +kernel`.

`emit` merely renders. `check` runs Lean on that rendering.
`replay` also requires byte equality with fresh output before checking.
The rendering includes the entire source in hexadecimal. Even extra
whitespace or a valid replacement proof invalidates exact replay.
Check the exit status. A failed Lean elaboration can print subsequent
declarations with recovery placeholders. Source comments in the
generated file map errors to the enclosing declaration. The trial generated warnings
for unused names in constant codomains. The revised translator writes
an anonymous binder when the name occurs in neither the remaining
parameter types nor the body of that quantifier.

## What the imports hide

The [trust assessment](expressions-trial/trust.md) found this accepted
program.

```text
(use Point Number low)
(def convert () Number low)
```

The generated body only mentions low. Lean converts the finite point
to its numeric index. The reverse conversion from an arbitrary number
fails. Try `check --explicit` to see `Fin.val`. This display option
was added after the trial. It sets Lean's `pp.explicit` when checking
and leaves the emitted program unchanged.

The [library](../../../Examples/ExpressionLibrary.lean) fixes the import
environment, supplies two models, operation and term constructors,
the observations and proof combinators. `use` lists names that can be
written explicitly. It does not control the transitive dependencies
or inserted coercions. Lean supplies binding, universe and implicit
argument inference, conversion, type classes, evaluation and the kernel.
The interval example also relies on definitional equality to match
the cancellation lemma to the compiled source expressions. There are
no domain-specific inference rules in the translator.

The small input grammar has no escape to a raw Lean command. The trusted
project environment and emitter still matter. Checking generated Lean
does not verify the front end against an independent source semantics.
Replay reuses the same translator and current imports. A systematic
translation mistake can survive, and axiom reports alone do not fix
which operation or proof was used.

## Cost and next choice

The three initial reports use the local snapshot named in the brief.
After review, the predicate exported as `inside` was capitalized to
`Inside` throughout, and the two Lean controls now spell their predicate
`Agree`. Those are the only edits to the author inputs and matched
control. The reports retain the original spellings.
Both authors worked with one frozen library. The enclosure author had
the finite example and no enclosure solution. The finite author wrote
the matched Lean control second. These are separate single-author
trials with existing examples. They do not compare populations or
measure time saved.

| Client | Input bytes | Generated Lean bytes | Replay |
|---|---:|---:|---:|
| Finite | 1,084 | 7,170 | 1.65 s |
| Changed suffix | 1,469 | 9,329 | 1.71 s |
| Enclosure | 1,035 | 6,651 | 1.51 s |
| Parameterized enclosure | 1,284 | 7,481 | 1.53 s |

One wall time per file with built dependencies, including regeneration,
comparison, Lake and Lean startup. These are revised outputs. The two
files with unused quantifier names require regeneration after the
binder change. Capitalizing the library predicate also changes both enclosure
translations. The finite baseline emits the same bytes as before.

The [direct control](../../../experiments/expressions/Direct.lean)
covers the original finite and enclosure cases together in 1,809 bytes.
The [changed Lean client](../../../experiments/expressions/Changed.lean)
takes 1,215 bytes including the axiom queries. Lean offers notation and
implicit arguments where the trial repeats types and propositions.
The common setup is a 71-line Lean library over existing work with
40 exports. The translator and CLI take 146 Python lines. Both author
changes used zero new host operations.

The reports all favor keeping Lean as the working baseline. The finite
author proposes constructing a new model. The enclosure author wants
to vary the carriers themselves. The trust assessment points out that
a test on concrete carriers can use unintended observations. Combine
these concerns by checking the same proof abstractly, then instantiating
it on two representations including one with no conversion to numbers.
Separately try constructing a fresh finite table and map from ordinary
library data. Compare these changes with Lean before spending effort on
type inference. Exact source replay and checking that a translation
respects an independently specified meaning are separate obligations.

The reports also refer to private scratch names. Use `Changed.lean`
for the finite author's Direct.lean. To reproduce the stale case in
`finite.forms`, insert `(def twice () Arrow (after shift shift))` before
follow and change only `(after prefix shift)` to `(after prefix twice)`.
Changing `pre` to `prefix` throughout Changed.lean reproduces the Lean
keyword conflict. For the trust probes use the public CLI suite above,
including the coerced index, invalid scope, false equality and edited
target. The private log collection scripts are unnecessary for these
checks.
