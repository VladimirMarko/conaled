# Can an author prove and use a completeness theorem?

Do two binary expressions have the same value under every assignment
in every small semigroup? Forget the parentheses and compare the
resulting nonempty words. This preserves precisely the equations common
to all such models. An author builds that argument, a decision procedure
and a substitution theorem using the existing expression reader.

## Replay

From the repository root in the development shell run

```sh
bash experiments/expressions/semigroups/replay.sh
bash experiments/expressions/semigroups/replay.sh --mirror
```

Each invocation builds the library imports and prints a fresh directory.
Inspect the combined `.forms` file, generated Lean and `explicit.log`
there. Byte replay invokes the same translator and displays selected
proof dependencies. The two projects share declaration names, so check
them separately. Each uses a direct Lean reference and independent
statements about the actual generated declarations.

[The first client](../../../experiments/expressions/semigroups/clients.forms)
assigns 0 to x and 1 to y when displaying words. The output is a
projection of [an answer with evidence](../../../experiments/expressions/semigroups/Compare.lean).
Read false as 0 and true as 1.

| Output | What was checked |
|---|---|
| `none` | The answer carries a proof that (xy)x and x(yx) agree in every model. There is no counterexample. |
| `some` with 010 and 001 | The free semigroup separates (xy)x from x(xy), despite equal lengths and multiplicities. |
| `some` with 01001 and 010010 | In the [nested program](scopes.md), using u twice in place of u followed by t changes the word. |

The negative branch supplies two free semigroup elements, equalities
to the normal forms and a proof that the elements differ. The displayed
lists discard proofs. The positive and negative cases use the author's
`solve`, whose result type is a decision about validity. Decidable
equality of variables is required here. It is absent from the
mathematical criterion. No inhabitant of the variable type or unit for
multiplication is assumed.

## What the library supplied

The pinned [mathlib free constructions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Free.lean)
already supply free magmas as binary trees, free semigroups as a head
and list tail, both universal properties, substitution, decidable
equality of nonempty words given equality of letters, the canonical
map between the free objects and an equivalence with the associativity
quotient. There is no need to develop a new quotient theory here.
The [ordered histories comparison](../../../experiments/expressions/histories/ListAnswer.lean)
studies a related factorization with empty answers and a unit.
The [binding library](../../../Examples/BindingLibrary.lean) handles
general signatures with fresh slots. In this client eliminating a local
amounts to substituting one tree for one variable. An option type
suffices to represent the additional slot.

[The exports](../../../Examples/FreeAlgebraLibrary.lean) specialize
the mathlib constructions to small types and explicit arguments.
They expose tree induction and evaluation, nonempty words, their
associative multiplication and evaluation into any given associative
operation, and the multiplication equation for that evaluation.
The remaining helpers provide equality operations, decision transport
along implications in both directions, and extension by a variable.
The existing expression and word libraries supply equality, chaining,
congruence and bit operations. These dependencies include substantial
mathematics, especially the existence and multiplication law of the
nonempty fold. The reader, kernel and algebra instances remain host
services.

## What the author proved

Read [the author library](../../../experiments/expressions/semigroups/laws.forms)
in declaration order.

1. `Preserves` is the equation for a map between two binary operations.
   By induction, `fusion` moves such a map through evaluation of a
   tree. At a fork use preservation once and apply congruence to the
   two induction hypotheses. This step needs no associativity.
2. `normal` evaluates each variable as a one-letter word and each fork
   as concatenation. For a chosen semigroup and assignment, `realize`
   evaluates words. Instantiate fusion with this map and its
   multiplication equation. This gives `factors` for every tree.
3. `sound` transports equality of normal forms through any realization.
   `complete` chooses the nonempty words themselves as the carrier and
   singleton words as the assignment. The two implications transport a
   decision on words to `ValidInAll`. The separating model is explicit.
   A failure of validity forces unequal words by `freeWitness`.
4. `replace` substitutes arbitrary trees simultaneously. Apply fusion
   to normalization as a map out of the tree algebra. Then factor
   through words using the normalized substitutes. The resulting
   `commute` proves that substitution descends to normal forms.
   `substitute` takes a valid equation through any such substitution.
5. `local` sends the newest slot to its seed and older slots to
   variables. `underTwo` uses `localCongruence` twice to carry a
   rebracketing through nested scopes. In a separate test, `permute`
   uses commutativity as an extra premise. Boolean conjunction hides
   the unequal words 010 and 001 for every Boolean assignment.

The [direct development](../../../experiments/expressions/semigroups/Direct.lean)
instead uses equality of homomorphisms out of the free magma. Matching
on generators proves the factorization and substitution equations.
The comparison translates between explicit associative operations and
Lean instances, with no restriction on assignments. For every tree pair
the two decisions return the same Boolean. Their local substitution
operations agree, and both concrete scope trees match the direct ones.

## Change and decision

After freezing both first clients, the reader and the exports, I
reversed the arguments to multiplication. This was a coordinator
experiment with the original development in context. It provides
evidence of reuse, with no independent productivity comparison.

[The extension](../../../experiments/expressions/semigroups/variation.forms)
proves associativity of the opposite operation. The author uses
`fusion` to move from evaluation of a mirrored tree to evaluation with
opposite multiplication. Reusing `factors` in the opposite word model
then computes the word in reverse order. Validity is preserved and
reflected because taking the opposite twice restores the original
operation. The [changed comparison](../../../experiments/expressions/semigroups/Variation.lean)
independently observes the head and tail as a list and proves list
reversal for every tree by induction. The nested example changes
from 01001 to 10010. Its equality with the mirrored target remains true.

During the trial no changes to the library, reader, original proofs or clients were
needed. After the trial the two launchers were combined with the
`--mirror` option. During review five exported theorems and their references
were renamed to follow Lean conventions within the author alphabet. The
counts below use the published spelling. The direct induction used the case names of
mathlib's multiplication recursor. In the author file the name r
collided with an earlier declaration. Renaming the new parameter to
rho fixed it. In the original client, `compute` failed to synthesize
a decision directly for the defined associativity predicate. Giving
the explicit three-bit quantifier let Lean decide the same claim.
The generated decision definition produces a class reducibility
warning. It is consumed explicitly. No global instance was installed.

| Input | Lines | Bytes |
|---|---:|---:|
| New Lean exports, plus one import elsewhere | 62 | 2,598 |
| Authored library | 118 | 7,164 |
| First authored clients | 53 | 2,994 |
| Added interpretation and results | 56 | 3,394 |
| Direct Lean reference | 52 | 1,992 |
| First comparison and answer display | 60 | 2,058 |
| Reversal comparison | 38 | 1,364 |

The generated files were 53,424 and 70,131 bytes, including the
original bytes in hex. Each replay took about six seconds on a local
run using Lean 4.35.0 with warm dependencies, including startup,
checking the translation twice and building the direct comparison.
The files cover different sets of results. The direct route uses
mathlib homomorphisms and extensionality immediately. The author
spends additional effort proving the more general fusion lemma and
supplying explicit types, intermediate expressions and proof arguments.

As a separate probe the [source checker](correspondence.md) reached
the unsupported program diagnostic on the first combined project.
Its preceding declaration checks succeeded. Its two execution patterns
do not cover these clients. Keep the host evaluation and the connection
of the actual generated terms to their source as separate trust boundaries.

Keep the free constructions and the proof by fusion available as
library techniques. Preserve the direct route for short proofs via
universal properties. Next compare the cost of exposing generic
homomorphisms and extensionality with explicit induction. The ability
to choose a new preservation law without new host support is worth
retaining. Better inference of repeated arguments and better ways to
combine files remain author-interface problems.
