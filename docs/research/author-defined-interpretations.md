# Author-defined interpretations

For [#854](https://github.com/VladimirMarko/conaled/issues/854), keep model
construction and interpretation available through ordinary definitions.
A fold earns its place when a proof ranges over generated expressions.
When the builder already has a proof about the whole input, applying it
directly takes less setup. This experiment uses Lean as the host, without
adding a primitive for models, a search engine or compiler hints.

## Source judgments and observations

In [Updates](../../experiments/interpretations/Updates.lean) (#859), a
generator updates a natural state and emits its Boolean policy and new
state. A program acts on one input state. The empty program returns it
and emits nothing. Sequential composition passes the returned state to
the next program and concatenates events in execution order. Observe the
final state and either the ordered events or their ordered state fields.
From 3, increment then double yields 8 with observations 4 and 8.
The reverse order yields 7 through 6. Changing just the first policy
leaves the entire erased function unchanged. Evaluating at 3 and reading
the first policy separates the original functions, ruling out any left
inverse even with access to all erased runs.

There are two ways to build this argument.

* In the direct construction, `Implementation x` contains a runnable
  erased action and a proof relating it to the chosen full action x.
  `compose` uses map over concatenation and congruence of the two input
  equations. The author composes two certified atoms without any syntax.
  Rewriting with `i.property` in the last congruence goal would abstract
  the index of `i.val` and leave `i` at its old type. Applying
  `congr (congrArg seq i.property) j.property` avoids that invalid motive.
* For generators G, a list is initial for an element and a G-indexed family
  of unary operations. `run` computes the two defining equations and
  `unique` proves equality of functions for every other solution, by list
  induction. There is no quotient by agreement of final states.
  `run_append` derives the composition rule for actions using associativity.
  `fusion` uses uniqueness to lift two local preservation equations.
  `erase_run` applies it to the event projection. This compares the whole
  composed interpretation with the independently specified plain one.
  `state` is a projection of that comparison.

Adding reset needs one generator value and no new preservation proof.
The independent counting interpretation needs a base and step. Connecting
its answer to the observed event count needs one induction generalizing
the state. Generators here contain host functions. An author cannot inspect
the syntax of an arbitrary update or introduce a binder just by choosing
another function. A generator that emits two events would break the
one-per-generator counting proof.

## Dependent settings

[Settings](../../experiments/interpretations/Settings.lean) (#861) uses
the same list fold for a different language. A schema is a pair of guard
lists. A guard checks positivity of the base or reads a previously bound
choice by a finite index. There are zero such variables in the first list
and one in the second. Each stage always permits the right alternative.
Taking the left requires every guard. The reference source is
`⟨[.positive], [.left 0]⟩`. The predicate interpretation agrees by
reduction with [#319](../../Examples/NestedSetting.lean). Representing
an empty conjunction separately avoids an extra conjunction with truth
in the singleton case.

The program can now compute the two selections from the guards.
`correct` proves agreement of the Boolean fold with the predicate fold,
including the empty list. `choose` extends the environment with the first
result before running the second list. `points` converts between admitted
bit records and the actual nested sum fibers in both directions for every
schema. Proofs of admissibility are irrelevant here. This argument would
not reconstruct arbitrary proof-relevant payloads from bits.

At base 1 both first choices exist. Only the left admits a second left.
`no_fixed_second` therefore excludes every predicate of the base alone.
A single readable generic bit suffices for this example. Another encoding
would pattern match on the first sum directly. The direct `chosen` program
also works, but bakes the two tests into its clauses.

A substitution word acts from the outside in, so the rightmost map runs
first. `index_append` identifies concatenation with function composition.
`payload` compares a full dependent pair for every word with the reference
argument and its reindexed finite value. Successor after doubling at 2
selects value 6. At zero the two orders give 2 and 3. The program computes
the selected point. Lean still forms its dependent pair, the interpreted
presentations and the categorical slices. No object-language constructor
for arbitrary categories was needed. Try a third dependent binder before
generalizing the fixed two-stage schema.

## Requesting a proof

[Replay](../../experiments/interpretations/Replay.lean) (#860) makes a
request an ordinary application with an explicit dependent result.
`Rule` and `request` have no knowledge of cubes. In the tree example use
`request (Goal := Goal) (treePatching (𝟙 flags)) derive`. Inspect
`#print derive` and replace the rule with `expanded` to see a manual
pasting proof. Both replay from explicit applications without tactic
search for the derivation. This is deliberately a baseline. The wrapper
alone saves no proof work and direct application is shorter.

The rule fixes the tree projection, chosen composition and law. For
level-zero fibers it raises the total and parameter maps to level one.
It projects first through `forgetPatch`, then `underlying`, to classify
the family. The inverse presentation square followed by the raised
classification square gives the displayed pullback. Separate pullback
laws recover the original composition and patch including its inverse
path. The last conjunct gives code restriction for arbitrary successive
substitutions in contravariant order. These are the existing mixed laws
at the strength required by #850. The comparison across three sum
presentations belongs to that separate pilot.

The square computes over both empty patches. Without a patch, use
`filled`. The result type of `with_patch` shows the additional argument
needed for local classification. A single choice on the nerve projection
cannot equal both selected operations at the empty stage. Even knowing
both endpoints of a particular filled line does not determine its interior.
Naturality from dimension zero forces equality of the global endpoint
terms. The fresh one-dimensional arrow still reads the supplied group
element. This separates those observations on actual lawful choices,
without asserting equality of all their composition operations.

The same request form serves the noncubical family with a nonidentity
restriction and double followed by successor. The author projects both the code
comparison and the recovery isomorphism from the returned result.
Naturality of that map checks the restriction square. A new data-valued
request for the greatest index of a nonempty buffer returns
an index and a proof against every competitor. It requires no change to
the checker or the request form. Both clients still supply their own
mathematics.

## Host inventory and cost

Lean supplies dependent functions, variables and binding, inductives,
recursion, equality and its eliminator, definitional conversion, levels,
elaboration and kernel checking. The update syntax has no binder.
The schema syntax defines its own finite variable access and substitution
words. Its interpreter still uses host substitution. Lists, the algebras,
their maps, admissibility, the rules and all observation proofs are library
definitions. `Encoded` replaces recursive evaluation of directly authored
words with polymorphic eliminators. `encoded_run` proves agreement for
every generated word. Converting an existing list still uses recursion,
and uniqueness still uses induction. The encoding lives one level higher
and makes no parametricity claim about arbitrary inhabitants.

Updates was frozen before Settings and the tree request and expansion
before the two later requests. This was one author's sequential comparison.
The existing noncubical example was known in advance. No #117 client was
used. There were no checker edits. Building the direct composition took
two congruence repairs, including the invalid motive above. Switching the
guard interpreter to optional conjunction removed a conversion at the
reference boundary. The later noncubical call needed an explicit
`(2 : Fin 3)` because the expected object did not synthesize its numeral
instance. The buffer requests at 0 and 7 reused one definition unchanged.
The author still writes each goal family and provides the rule. A
frontend could show the expansion and open arguments, but these examples
give no reason to privilege a particular notion of model.

Run from the repository root with the standard pins. Only the temporary
output directory is added to the import path.

```sh
direnv exec . lake build Examples.NestedSetting Examples.SmoothMixedCodes Examples.NonCubicalClassification
direnv exec . lake env bash -eu <<'SH'
a=$PWD/experiments/interpretations
d=$(mktemp -d)
export LEAN_PATH="$d:$LEAN_PATH"
for name in Updates Settings Replay; do
  timeout 180 lean -EhasSorry -j1 -R "$a" -o "$d/$name.olean" "$a/$name.lean"
done
SH
```

Adding `-Dprofiler=true -Dprofiler.threshold=0` on separate runs gave
the following single samples in milliseconds. To measure the tree setup,
truncate Replay before the named theorem, then close `Tree` and `Replay`.
The prefix rows are separate processes. A concurrent build competed for CPU. Noise exceeds some differences.

| Input | Elaboration | Type checking |
|---|---:|---:|
| Updates | 101 | 22.7 |
| Settings | 97.9 | 35.8 |
| Replay before selected | 240 | 288 |
| Replay before expanded | 485 | 756 |
| Replay before empty | 553 | 492 |
| Full Replay | 515 | 732 |

The profiler categories exclude the separately reported import time and
can overlap. The measurements do not rank author productivity or isolate
the kernel cost of one application. Retain the fold and direct expansion
as examples. Defer a dedicated model primitive. Revisit when a different
judgment cannot be expressed or more clients repeat the same comparison
proof despite having the necessary hypotheses.
