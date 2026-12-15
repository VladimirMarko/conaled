# A local action is a program too

In [#1025](https://github.com/VladimirMarko/conaled/issues/1025), keep the
[ordinary language and compiler](scopes.md). Give a separate reading to
the authored program **and** to the meaning of a local binding. Both can
change, including independently. A semantics that recognizes a particular
program from its helper names can miss a change to the tree even when
it correctly predicts every output of the original executable.

## Design challenge

All three assessments used the same [brief](../../../experiments/expressions/family/brief.md)
against the prepublication semigroup development. The subsequent five
export renames leave the direct free algebra client unchanged. These
reports are preserved as submitted.

* [Semantics](../../../experiments/expressions/family/semantics.md)
  found a changed weakening operator. Insert a local that immediately
  returns its newest slot. The first interpretation erases it even in
  open code. With two passes and addition at 1 and 1 the reported values
  are 74 and 184. So compare the defining equations of weakening, recover
  the tree, and check the selected local action on arbitrary children.
* [Feasibility](../../../experiments/expressions/family/feasibility.md)
  found that pushing weakening to the leaves can lose definitional
  equality of the installed terms. Keep an explicit weakening node.
  Distinguish reversing emission at every local from exchanging just
  the final two chunks. Their first four bits can differ.
* [Alternatives](../../../experiments/expressions/family/alternatives.md)
  proposed asking an author for a naturality theorem and recovering a
  handler by evaluating it on constructors. This can accept a handler
  whose definition the reader cannot expand. I formalized the proposed
  characterization. The reader uses syntax for the smaller fragment
  where it can recover the law automatically.

The three assessments shared the scope example and the limitations of
[the first validator](correspondence.md). The crossed examples below
test their common assumption that program and action can actually vary
independently. Keep the finite grammar as a library experiment. For
a chosen pair of carriers an author may have a much cheaper
[`Compatible` proof](../../../Examples/ScopeLibrary.lean) than naturality
over all carriers. For a new effect or a constant outside the target
signature, check target expressibility first. For example, interpreting
both inputs as nonempty lists and combination as append keeps all
expressions here nonempty. A handler that always returns the empty
word already needs a different contract.

## What the reader knows

The independently resolved [interface](../../../experiments/expressions/family/Wiring.lean)
fixes the binding signature, constructors, one-slot assignments, ordinary
binary combination and wiring from the selected action through both
interpretations and the machine. The printed blue branches in this
interface are holes. The [reader](../../../experiments/expressions/family/ReadPlan.lean)
compares the remaining equations after resolving parameter labels to
indices. It checks all declarations with the earlier structural validator,
including explicit proof references. It uses the earlier ordered global
resolution when following a named definition.

The object language has two inputs at depth zero. A local's right child
adds one slot. A reference to the newest slot is `here`, and `outer`
moves an entire expression under a fresh binder. Previous definitions
can name subtrees at the given depth. A host lambda changes the indices
of host parameters alone. In the main local action, host index zero
names the family of children. In a helper it names the passed result.

The [independent evaluator](../../../experiments/expressions/family/Family.lean)
reads the blue branch in a small algebra. The left child computes a seed
`s`. The right child gives a function `b` of a fresh value. Every call
reuses the same surrounding assignment. For an arbitrary binary operation
`f`, a recipe can return the seed, call the body with any recipe or
combine two recipes in order. A fully applied four-parameter helper
may use its argument, call the body and combine results. It cannot
invoke another helper. The argument to an empty assignment is allowed
only in its prescribed role.

## How the proof travels

Given related seeds and operations that take related arguments to
related results, induction on the recipe proves preservation. Induction
on the indexed tree uses that lemma at every local, with the induction
hypothesis for the right child quantified over all related fresh values.
Two specializations give independently useful observations.

1. Relate code to a value by evaluating it at arbitrary runtime inputs.
   The existing [stack machine theorem](../../../Examples/ScopeLibrary.lean)
   gives execution with an arbitrary saved tail. The code is chosen
   before the runtime inputs. The [installed client](../../../experiments/expressions/family/Client.lean)
   checks both branches of the actual action on arbitrary children and
   compares the installed program to a re-encoding of the selected tree.
   The [shared installation proof](../../../experiments/expressions/family/Installation.lean)
   uses `encoding` for **every** such tree given the local action equation
   at the requested interpretation. Renaming under a binder uses the existing contextual
   algebra theorem. This yields the actual named lowering and direct and
   compiled answers, without using any answer supplied by the author.
2. Relate a free magma tree to its evaluation by a fold. The [second
   client](../../../experiments/expressions/family/Expansion.lean)
   uses the direct [semigroup criterion](semigroups.md) to characterize
   agreement under every small associative operation, even for two
   different programs and actions. It reuses the direct library only.
   Expansion forgets sharing and binder sites. Normalizing also forgets
   parentheses. Neither observation suffices for exact repair of
   [occurrences and author text](../linked-repair.md).

The same second client proves `recovery`. Apply a polymorphic handler
to the algebra of recipe constructors. Evaluation of the resulting
recipe agrees with the handler everywhere exactly when the handler
commutes with all maps preserving the seed and both operations.
One direction uses the recipe relation on the graph of the map. For
the other, each evaluation is itself such a map. This statement is
about the interface with a seed, unary body and binary operation.
An arbitrary authored action on all children may inspect other
arguments. Even on the smaller interface a polymorphic type supplies
no preservation evidence to this reader. The [law experiment](law/README.md)
checks an explicit preservation proof and reuses the same program reader
and installation theorem without extending the finite recipe grammar.

## Counterexamples and frozen trial

The [replay](../../../experiments/expressions/family/replay.sh) runs
both complete originals, then crosses the programs and actions after
removing the old answer claims. The first action is `b(s)`, the
second `f(b(s),b(b(s)))`. The same client works in all four cases.
Renaming the host parameter of `outer` gives byte-identical selection
text. The altered weakening from the design challenge fails at
`user_outer`. Returning the empty assignment's filler directly fails
in the blue branch. Supplying the adjacent translation for the original
source fails at `rhsOfU`.

[Emission controls](../../../experiments/expressions/family/Controls.lean)
compare the second program with itself under a reversed helper.
Inputs 0 and 0 conceal the change. On 0 and 1 the first four bits
change from 1010 to 1100. Both translations typecheck. The comparison
copies the first selection under a fresh name and checks the second
machine against it for every saved tail. The free word criterion
independently refutes universal associative agreement.

I froze both scripts, the Lean modules, reader, author exports and
their dependencies before choosing [the additional program](../../../experiments/expressions/family/trial.forms).
This was a coordinator trial with the design and examples in context.
The new action is `b(f(s,s))`. Three locals successively bind two
copies of y, two copies of yyx and four copies of yyx. The last body
weakens the earlier expression yyx through two binders and appends
the newest value. The authored proof `expected` gives five copies
of yyx for arbitrary x and y by conversion. The ordinary replay and
the separate reader both succeeded on the first program without
support changes. The new selection contains three binds, two successive
weakenings of a compound expression and `.body (.pair .seed .seed)`.

## Replay

Use the repository development shell and trusted local inputs. The
optional third argument of `check.sh` is executable Lean supplied by
the caller. Each invocation needs a new output directory.

```sh
d=experiments/expressions/family
out=$(mktemp -d)
lake build Examples.ExpressionLibrary
python3 scripts/forms.py emit "$d/trial.forms" >"$out/Project.lean"
python3 scripts/forms.py replay "$d/trial.forms" "$out/Project.lean" --explicit
bash "$d/check.sh" "$d/trial.forms" "$out/trial"
bash "$d/replay.sh"
```

The first three commands after choosing the directory remain usable
without the validator. Inspect the [driver](../../../experiments/expressions/family/Check.lean),
captured `input.forms`, installed `live/Project.lean`, `live/Selected.lean`
and `live/Client.log`. The complete trial is 70 lines and 4,066 bytes,
including the repeated interface. Emission produced 23,798 bytes
including the hex source. The additional selection was 236 bytes.
At the original #1025 checkpoint the fixed client was 124 lines.
Across its seven new Lean files there were 542 lines including 65 of interface text and its wrapper, 143 for
the reading rules and 36 for emission controls. This charges the
library implementation separately from an author's proof by conversion.
The direct indexed alternative avoids the host binding and interface
checks when the author is happy to write the tree in Lean.

On a warm local Lean 4.35.0 run, emission took about 0.02 seconds,
compiling the generated project 1.3, running the driver including
loading both environments 6.7, checking the selection 1.1 and
checking and running the client 1.2. The whole trial with support
compilation took 18.5 seconds and the multi-project replay about
106 seconds in separate runs. These include process startup.
Depth limits of 128 in the term reader and the two expansion walks
are independent. Aliases, helper arguments and body calls can
duplicate work. There is no bound here on total expansion as a
function of depth that makes these tools suitable for hostile inputs.

## What remains conditional

The kernel checks structural correspondence given successful validation
and checks execution of the concrete plan. The theorem's premises still
include successful evaluation on the captured inputs and agreement
between its result and the serialized selection. Host capture of bytes,
loading of declarations, dependency integrity and the handoff between
processes remain separate obligations. The semantic reading is defined
by the restricted reader, with the installed equations checked for
each actual client. There is no general theorem interpreting arbitrary
Lean definitions. [#1024](https://github.com/VladimirMarko/conaled/issues/1024)
pursues materialized evidence. Independently, test an author-supplied
law for recovery outside the grammar and measure the cost of preserving
sharing before enlarging the accepted fragment.
