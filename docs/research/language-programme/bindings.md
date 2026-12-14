# Can authors choose a binding language?

**Yes for these two raw languages.** A single [library](../../../Examples/BindingLibrary.lean)
lets an author specify how many variables each child can see, which
positions need values, what counts as a value and what the operations
mean. The author supplies the operation tables in ordinary expressions.
The library relates its executable test to the existing predicate and
exposes simultaneous substitution and evaluation. No reader change
was necessary.

## Start with two slots

In the [second language](../../../experiments/expressions/bindings/split.forms)
a binary operation called difference computes `x && !y`. A second
operation evaluates its **right** child to a bit. It then gives its
**left** child two fresh variables holding that bit and its complement.
The earlier environment remains available.

The example has two free variables, red and blue. Inside the left child
the author takes the difference of the two bound variables, then takes
the difference of that result and the free red variable. The right
child reads blue. The result for any environment is the value of
blue conjoined with the negation of red. On the identity environment
it is true. Exchanging the free variables gives false.

[Direct Lean controls](../../../experiments/expressions/bindings/ReadTwo.lean)
check both arities, both child depths and the entire term. After
substitution the two older slots have exchanged places and both
bound variables stay fixed. Independently, exchanging the bound slots
or capturing red with the first new slot changes the original answer
on the identity environment.

Difference is a value constructor. The operation introducing two
slots is a computation and requires a value on its right. Using the
entire program as its own right argument fails. Moving the restriction
to the left makes this tree legal because the left child is a difference.
Changing the status of the constructors also changes whether that
child qualifies as a value. Neither policy change edits the tree.

## A second author choice

In the [first language](../../../experiments/expressions/bindings/local.forms)
one operation is a nullary value returning true. The other evaluates
its **left** argument, which must be a value, and supplies it as the
only new slot of its right argument. Its program reads the free red
variable and returns the newly bound one. Substitution of the constant
returns true for every environment. Supplying a computation as the
first argument fails. [The check](../../../experiments/expressions/bindings/ReadOne.lean)
uses the underlying syntax and a bare application of the ordinary
algebra evaluator.

These examples use red and blue both as names for the two symbols
and as bits in the policies. They are separate inputs. In particular
the restriction is indexed by a symbol and an argument number, while
the result status depends just on the symbol.

## What substitution forces

The [general theorem](../../../SquareKit/DependentValueSubstitution.lean)
covers arbitrary proposition-valued policies and finite arities. For
any given simultaneous substitution, these are equivalent.

1. Substituting into every admissible program gives an admissible program.
2. If any argument position in the signature requires a value, every
   replacement is a value.

To see necessity, take one such operation and a free variable. Put
that variable in **every** argument, referring to the old context under
each binder. This makes an admissible test whatever the other positions
require. After substitution the required argument contains the replacement
renamed into a larger context. Renaming reflects the predicate, even
for a map that identifies variables. Thus the replacement had to be a
value. This recovers the [history test](scoped.md) without restricting
how many variables can be introduced at the test position.

For sufficiency one might split on the existence of a required argument.
The proof instead reasons locally, without deciding existence. At an
application we need evidence for its result only if its incoming flag
is true. The outermost flag is false. At any child the flag itself
supplies a witness to existence. This licenses the old substitution
theorem where needed. In particular, when no position requires a
value, all substitutions preserve programs, even with a nonvalue
replacement. [The two-slot controls](../../../experiments/expressions/bindings/ReadTwo.lean)
include that case.

This is a uniform condition over programs. [#993](https://github.com/VladimirMarko/conaled/issues/993)
asks what a *particular* program needs. The evaluator already obeys
substitution on arbitrary raw syntax, including rejected examples.
The test proves structural admissibility only. A policy can be decided
correctly yet be inappropriate for an intended operational semantics.
The history example's separate argument that each value denotes one
pure result remains necessary there.

## Author and library boundary

The [underlying syntax](../../../SquareKit/DependentTheoryMaps.lean)
is indexed by the type of free variables. A new scope of size n uses
the sum of `Fin n` and the old variables. Access through a variable
argument and access through a freshly bound one are different injections.
A signature and each type of raw terms live in `Type 1`. The reader
already allows types in that universe via `Large`. Symbols, variables
and the semantic carrier are small. No resizing is used.

The [common author text](../../../experiments/expressions/bindings/common.forms)
builds a dependent two-child family from the empty family and extension
by one case. An initial prototype provided this pair directly. Moving it
to the author file leaves arity and the scope of each child under author
control. The host supplies the inductive tree, its generic operations,
the finite index operations, a dependent Boolean eliminator, the
[contextual evaluator](../../../SquareKit/DependentContextualSemantics.lean)
with unused judgment components set to false, and the structural
induction proving reflection of the Boolean test. The author chooses
the two algebras and specializes the laws to concrete replacements.
The Lean controls check intent independently of proof of membership.
The reader remains an unverified translation step.

| Source | Setup and other definitions | Algebra definitions | Author proofs |
| --- | ---: | ---: | ---: |
| Common interface | 16 physical lines including spacing | 0 | 0 |
| One slot | 19 nonblank lines | 5 nonblank lines | 11 nonblank lines |
| Two slots | 22 nonblank lines | 9 nonblank lines | 13 nonblank lines |

There were zero edits to the [history simulation](../../../experiments/expressions/observation-trial/forms/change.forms)
(`respect`) and its handlers. The new Boolean algebras do not instantiate
that simulation. Their own handler definitions and helpers occupy lines
23–27 of `local.forms` and 28–36 of `split.forms`. Comparing those blocks
alone gives six insertions and two deletions. Both examples instantiate
the same generic evaluation and substitution laws.

Count proof blocks from `prove` to their closing parenthesis. Comparing
only nonblank proof lines gives five insertions and three deletions.
Comparing the two individual files with Git gives 31 insertions and
21 deletions. This is the size of a change between two deliberately
different examples. It does not estimate the work of an independent
user. The host side adds a 106-line library, an import, the general
substitution comparison and 111 lines of independent cases. This buys
reuse of a particular binding representation and algebra. It gives
no assurance that it can express all dependent judgments or new
notions of scope.

## Replay

Run in the development shell at the repository root.

```bash
bash experiments/expressions/bindings/replay.sh
```

The evidence directory contains both complete inputs, generated Lean,
printed definitions, proofs and dependencies, and separate logs for the
independent checks. Lean reports unused arguments in the generated
constant functions. Run the [earlier replay](scoped.md#replay) as well
for the history grammar, interpreter and capture controls.
