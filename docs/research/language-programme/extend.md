# What survives a new operation?

A splice takes its heading from one edit and its body from another,
both run from the same input. Adding it invalidates the old claim
that exchanging fields is impossible. It leaves that theorem intact
for the old programs. Can we keep those programs and their proofs
exactly as written?

**Yes, with two different costs.** For new syntax that expects
extensions, try the existing sum of operation signatures and compare
the interpretations one operation at a time. For a finished
polymorphic language, embed whole old programs and state clearly
which old constructors need a second version for new children.
Keep the original direct representation when this extra structure
would serve just one small change.

## Restricting an interpretation

Represent an old edit by a finite tree. Sequence has two ordered
children, restoration has one, and skip, append and copy have none.
Extend the signature by a single binary symbol. The
[inclusion](../../../experiments/expressions/documents/extend/Vocabulary.lean)
keeps every node and argument. Reading the old operations back and
interpreting any splice as sequence gives a left inverse. Its choice
for splice is immaterial on the image. It would give the wrong
semantics on a general extended tree.

[Restricting the algebra](../../../experiments/expressions/documents/extend/Actions.lean)
recovers the old interpretation for any carrier and append operation.
This recovers both document execution and symbolic execution on rows.
[Consequently](../../../experiments/expressions/documents/extend/ExtensionRows.lean)
old inputs compile to the same first-order term and satisfy the old
characterization by field origins. One fresh splice realizes **every**
pair of rows. Use the previous constructor for a plan with the desired
heading and the original body. Independently use it with the original
heading and the desired body. Taking these two outputs also realizes
exchange, so the inclusion is proper.

### What must be proved again?

Take a relation between two carriers, possibly in different universes.
An operation is compatible when applying it to pointwise related
arguments yields related results. The [generic proof](../../../SquareKit/GuardedTheory/OperationRelation.lean)
gives two equivalences.

* Compatibility at every operation is equivalent to preservation by
  every open term at related assignments with small variable sets.
  A single operation applied to its own finite set of variables
  recovers each local test. The forward proof by induction allows
  variables in any universe.
* For a signature sum, compatibility is equivalent to compatibility
  on the two restricted old algebras together with the tests for
  just the newly added operations.

Use as relation the square that maps both fields along the same
function before or after each action. The five old cases are checked
once on arbitrary related child actions. The only new case takes the
first projection of one child's comparison and the second projection
of the other's. [The precise condition](../../../experiments/expressions/documents/extend/ProgramChecks.lean)
on the function is preservation of appending one bit. Each append
leaf recovers that equation. No injectivity assumption is needed.

[Extend again](../../../experiments/expressions/documents/extend/Again.lean)
by a unary operation exchanging the output fields. The one new case
applies swap to a child's comparison. This operation is definable
using sequence, splice and two copies. The previous splice increased
expressiveness, while this second addition merely shortens some terms.

The same tests distinguish a threaded implementation of splice from
one using the same input twice. Changing append to invert the bit
changes an old program and fails the operation test for the identity
comparison. Appending a skip to each included tree passes the action
test but fails tree recovery. [A final control](../../../experiments/expressions/documents/extend/Boundaries.lean)
relates Unit to a selected type in a larger universe. It preserves
all operations while one predicate changes from true to false. Claims
about guarded judgments need additional evidence.

## Keeping an old author file

Append the [new declarations](../../../experiments/expressions/documents/extend/expand.forms)
to the [old file](../../../experiments/expressions/documents/author/edit.forms)
and the [packaged constructors](once.md). An old program accepts five
operations. The embedding accepts six and ignores the last. On these
programs the old term and new compiled term are definitionally equal.
The previous simulation proves the entire embedded case.

When a sequence or restoration may contain a splice, it needs a
handler for that child. The author supplies these two mixed cases
and the new splice case. An old proof about generated children does
not by itself imply compatibility for arbitrary related actions.
The latter is the extra preparation that made the single new case
sufficient in the signature approach.

[Tree recovery](../../../experiments/expressions/documents/extend/Bridge.lean)
commutes with the inclusion of all generated old terms. Going further,
[reconstruction](../../../experiments/expressions/documents/extend/Rebuild.lean)
identifies the extended trees precisely with the subtype carrying
generation evidence. Recovery after reconstruction gives the same
tree. Reconstruction after recovery gives equality at the full
polymorphic program type. There is no such claim for arbitrary
functions supplied without evidence.

[Comparison](../../../experiments/expressions/documents/extend/WideChecks.lean)
recovers the prescribed [trial tree](../../../experiments/expressions/documents/splice/change.md)
with both copies intact. We also sequence the original example with
the new trial and restore the heading. The result keeps the heading
and uses the original heading followed by 1, 0, 0 as its body.
For every generated program one marker suffices to prove equality
of the two row pairs via the previous injectivity theorem. Projection
then gives identical target terms. [The client](../../../experiments/expressions/documents/extend/Use.lean)
runs the compiled reconstruction of every tree with an arbitrary
stack tail.

## Cost and scope

In [the independent trial](splice.md) the direct submission added
25 lines. The expression submission added 55 and removed 12.
The extension experiment above keeps the initial clients unchanged.
It adds 84 lines of author text, including a second example. It
reuses 59 lines of introduction proofs and packaging. Both the
trial and the new experiment use the ordinary reader unchanged.
There is no automatic discovery of the inclusion or of invalidated
theorems.

The Lean comparison adds 42 lines for the general relation lemmas
and an import in the public entry point. The example needs 197 lines
for the vocabulary, actions and row proofs. The controls and second
extension add 143. Relating the two presentations, checking the
author examples and proving the equivalence and execution result
take another 209. These physical counts include comments and blanks,
exclude replay and documentation, and cover more obligations than
the submitted changes. They measure neither author speed nor a
general advantage. In particular a versioned interface moves work
into specifying the inclusion, checking the mixed cases and reviewing
how much of the old characterization survives.

This is finite syntax with operations of fixed arity. A unary local
edit restores a field and introduces no variable. [Binding signatures](scoped.md)
require different treatment of children in extended contexts.

## Replay

From a development shell at the repository root run

```bash
bash experiments/expressions/documents/extend/replay.sh
```

Inspect the reported directory for the assembled input, emitted Lean,
explicit arguments and proof dependencies in `proofs.log`, and the
module logs. The checks are about the generated terms and the specified
machine. Review the input against the translation. The reader, host
execution and printed observations remain outside the kernel proofs.
