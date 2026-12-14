# Checking binding after elaboration

A faulty translator passed its own replay and produced a well-typed
definition with no axioms. It selected the inner argument where the
[actual input](../../../experiments/expressions/binding/pick.forms)
asked for the outer one. **An independent interpretation catches
the error.** Comparing syntax catches additional edits that preserve
the function. These checks have different uses.

## Four programs

The [contract](../../../Examples/SelectorSource.lean) recognizes
four exact ASCII texts. Each defines `pick` on a number x and a
proof h that x is below four. It returns a function on a second
number y with the same requirement k. The body forms a point from
either x and h or y and k. It takes the parity of the point or
returns the point where a number is expected. For this last case
the contract explicitly assigns the meaning of extracting its value.

The standard [translator](../../../scripts/forms.py) accepts a much
larger grammar. This experiment fixes the spelling, whitespace, imports,
telescope and declaration name. There is no claim about other source
files, even changes of bound names in the source. Each admissible text
is independently constructed by `Request.source`. The theorems
`recognized` and `complete` give both directions for this finite reader.

### What the kernel checks

[Meaning.lean](../../../experiments/expressions/binding/Meaning.lean)
imports the **actual emitted declaration** and includes the input text.
The proposed request is a witness. The kernel checks its source equality
and that the function agrees at **all** legal arguments with the direct
arithmetic in `Request.eval`. The proof uses definitional equality,
including proof irrelevance. The theorem `realized` then obtains the
recognizer's answer and the all-input equation. Reducing the source
match directly while introducing binders reached the recursion limit.
Separating the closed string comparison with `decide +kernel` kept
the theorem within the existing limits.

The checked meaning does not depend on the provenance string in the
artifact. Replaying `forms.py` compares emitted bytes and invokes Lean.
That check is useful for stale artifacts. A systematic error in its
translation can be reproduced identically.

### What the host checks

[Inspector.lean](../../../experiments/expressions/binding/Inspector.lean)
reads the selected constants from Lean's environment. It requires the
source hex literal, compares the public definitions of Number, Point,
Valid, checked and evenOdd with references, and compares the type and
body of `AuthorText.user_pick` against a separately constructed
expression. It checks a definition without universe parameters.
Binder numbers in the body count from the most recent variable.

* The inner pair has indices 1 and 0. Two applications of
  [shift](../../../SquareKit/Internal/CoreSyntax.lean) give indices
  3 and 2 for the outer pair. `rebound` proves the two quoted
  parity bodies differ.
* `CoreSyntax.Expr.ofLean` discards binder names, including a
  generated name for an unused proof binder in the result type.
  It requires ordinary explicit binders. The comparison re-embeds
  the expression with canonical names. This keeps the exact argument
  positions and the proof argument, without reduction.
* The explicit projection mode allows a single `Fin.val` application
  around the selected point in the value requests. Its size argument
  contains literals outside that syntax fragment. The inspector first
  compares the projection head including the size against the one
  in an independently declared projection. It then checks the remaining
  body. The strict mode rejects both value requests.

The host operation is a diagnostic. It trusts environment access,
reference construction, expression comparison and the driver. The five
definition checks do not pin the transitive environment, the Lean
executable, or optimization choices. The proofs use the loaded library
and foundational arithmetic. Both routes trust the choice of input,
the file read and inclusion mechanism, loaded modules and Lean's kernel.
The evidence covers one selected function. This is no sandbox for
running untrusted code, proof of arbitrary elaboration, or decision
about a language-wide coercion policy.

## Changes that separate the checks

The [driver](../../../experiments/expressions/binding/trial.py) checks
the emitted function has no reported axioms in every case. It builds
each case separately. For rebinding it changes a private copy of the
translator so both emission and replay select y and k under the nested
lambda. For the library change it compiles a private copy of the same
module with `x.val % 3 % 2` in place of `x.val % 2`, rebuilding
the dependent fixture under that import.

| Case | Run at (2, 3) | All-input contract | Structural check |
|---|---:|---|---|
| Outer parity | 0 | proved | accepts |
| Wrong binder with its own proof | 1 | refuted | wrong body |
| Inner parity explicitly requested | 1 | proved | accepts |
| Outer and inner values | 2 and 3 | proved | require projection mode |
| Wrap h in `id` | 0 | proved | wrong body |
| Spell the first parameter type `Nat` | 0 | proved | wrong statement |
| Change the source hex only | 0 | proved | wrong provenance |
| Change evenOdd under the same name | 0 | refuted | changed import |

The run is an executable observation using `#eval`. Each refutation
has a [checked counterexample](../../../experiments/expressions/binding/Counterexample.lean)
at (3, 2), where the requested parity is 1 and both erroneous
definitions give 0. A failure of `rfl` alone would leave the
mathematical question open.

## When one test suffices

On the four contract functions the probe at (2, 3) gives four
different results. `distinguish` proves this separation. Then
`identifies` shows that if a function belongs to this family, one
probe determines its meaning. The changed import even passes this
probe. [Outside.lean](../../../experiments/expressions/binding/Outside.lean)
uses that success and the counterexample to prove the modified function
cannot be any of the four. Paying for membership can be harder than
proving the desired equation directly.

## What to carry forward

Use an independent interpretation for semantic claims. Add a projection
of the elaborated syntax where the identity of an operation or proof
matters. The [named choice reader](named-choices.md) already checks
selection from concrete tokens. [Scoped exchange](exchange.md) shows
how to test substitutions away from accidental agreement of values.
The [graph validator](../../../Examples/GraphTranslationValidation.lean)
checks a richer explicit payload with a primitive environment. Here the
kernel proof refers directly to the selected definition, and the raw
syntax check remains a host operation. No general source-to-artifact
theorem or categorical Lean backend follows.

A useful next test is to accept fresh names and an additional binder
without listing all legal files. Require a typed account of substitution
and test a new proof parameter that is invisible in the result. Preserve
the direct all-input proof as a control.

## Replay

From the project shell run

```bash
lake build Examples.SelectorSource
lake env python3 experiments/expressions/binding/trial.py
```

The trial expects the repository root, the pinned toolchain, the ordinary
Lake build layout and support for symbolic links. It uses disposable
directories. For the changed import it links unchanged siblings in
`Examples` because Lean searches that namespace in the first matching
directory. It recompiles both affected modules there. The two
`semantic False` lines mean a counterexample was required and checked.
The process fails on an unexpected outcome.
