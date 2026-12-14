# Define a comparison between different carriers

Create a file like [paths.relations](../../../experiments/theory-files/paths.relations).
The [earlier command](theory-files.md) remains available for observations
by common labels and substitutions. Here a model has its own size and
limits. A comparison supplies a matrix of allowed pairs.

## Try a request

In a project shell at the repository root, build once. Four numbers
supply the left state and choice, then the right state and choice.

```sh
lake build Examples.RelationReplay
src=experiments/theory-files/paths.relations
lake env lean --run scripts/Relations.lean "$src" check path negative 0 0 1 1
out=$(mktemp -d)
lake env lean --run scripts/Relations.lean "$src" emit path negative 0 0 1 1 > "$out/Proof.lean"
lake env lean -EhasSorry "$out/Proof.lean"
```

* Start with zero or more `op NAME ARITY` lines, then a single line
  `models`. Names use the [named choices](named-choices.md) conventions.
  Use one space between words. Omit comments.
* A `model NAME SIZE` has positive size N. Next write `limit` with N
  natural numbers between zero and N. At state x, the second input v
  and the output must be strictly below entry x. Zero permits no input.
  Supply one table per operation in declaration order. Write its name
  and 1, N or N² outputs for arity 0, 1 or 2, each between 0 and N−1.
  The second argument changes fastest.
* Write `relate NAME LEFT RIGHT` and all the matrix entries on that same
  line. List one row for each left value, one column per right value.
  A one allows the pair, a zero excludes it. Use `via NAME FIRST SECOND`
  to compose two previously named direct comparisons with a common
  middle model. The two matrices can have different shapes.
* Declare `program NAME`, zero or more `let NAME EXPR` lines, then
  `return EXPR`. An expression is a variable, a constant, `OP:VAR` or
  `OP:VAR:VAR`. Inputs are x and v. The newest binder wins after its
  definition. A variable hides a bare constant of the same name.

## Read the evidence

`check` asks whether each operation preserves the relation on its edge,
whether the requested program stays within the bound at every legal
input of every model on this route, and whether the requested pair of
inputs can travel the route legally. A composed comparison needs a
middle state and choice satisfying both edges and the middle limit.
The report also checks whether **every** related right input is legal
when the left input is legal. This last property is independent.

Use `emit` in place of `check` to obtain a proof for that request.
Use `refute strict negative 0 0 1 1` for a legal counterexample to
universal preservation. Use `missing path negative 0 0 3 1` when the
endpoint inputs have no connecting pair and `missing path negative 0 0 0 1`
when all such pairs violate the middle bound. Both require legal endpoint
inputs. A failed check alone implies none of these more specific claims.

Save and replay each proof separately. Inspect the type of `verified`
for the expected source, comparison, program, input pair and outcome.
The generated file compares the embedded source with the original file
at its absolute path. The theorem concerns the embedded text. The file
system and diagnostic comments are outside the proof.

## Which contracts compose?

The [finite models](../../../Examples/FiniteTheory.lean) still interpret
one base sort, unit and products. Each new base carrier is a nonempty
initial segment of the naturals. Authors choose its size, encoding by
numbers, operation tables and limits. Representation by arbitrary Lean
types is outside this file format. The same typed terms, stack compiler
and [relational compiler proof](../../../SquareKit/FirstOrderComparison.lean)
apply. The [reader](../../../Examples/RelationSource.lean) resolves both
edges against the same named middle model and shares the earlier operation,
table, bound and program readers.

1. **Open comparison.** `Link.Laws.preserves` compares runs on any
   two related environments, including inputs outside the limits. The
   relation can be any proposition on a pair of values. Matrix lookup
   supplies decidability for file checks. Under composition, choose a
   middle state and a middle choice witnessing the two input relations.
   They need not be equal. `Link.Preserves.via` uses
   [existential pasting](../../../SquareKit/RelationComposition.lean).
   Both squares use exactly the same middle computation, which supplies
   the output witness. This proof requires no search algorithm.
2. **Converse.** `Link.laws_iff` recovers the primitive laws from open
   comparison and a related pair whenever there is a constant. Two
   variables test any binary operation. A unary test repeats its one
   related pair. A constant ignores both variables but still needs an
   environment. In the forward direction the constant law supplies the
   pair. With an empty relation, open comparison holds vacuously while
   the constant law fails. [Shared labels](../../../Examples/TheoryClients.lean)
   supply the pair of zeros without an extra assumption.
3. **Admission.** [`Path.Admits`](../../../Examples/TheoryRelations.lean)
   additionally requires legal endpoints and, for two edges, a legal
   middle pair. The choices must fit the limits **at the corresponding
   states**. `Path.Bridge.results` follows any supplied middle pair
   through execution. `Path.results` gives admission again at all three
   models with those states and the three answers. This needs closure
   of the selected program as well as the two comparison laws.
4. **Transport.** Each direct edge reports whether a legal source implies
   a legal target for all related pairs. `Transports.admits` shows that
   two such checks suffice given related endpoint coordinates and legal
   left inputs. An empty row can still leave a source without a mate.
   The sample can succeed even if this universal check fails.

The [replay theorem](../../../Examples/RelationReplay.lean) includes
both the checked premises and the conclusions. The positive conclusion
gives open comparison for all programs, admission for all admitted pairs
for this program, and the concrete endpoint answers. The middle triple
printed by search, the first failed primitive arguments and the transport
diagnostics are informational. The counterexample command requires
admission and legal **endpoint** outputs. A broken primitive outside
the legal domain need not yield such a counterexample.

## Compare direct Lean with files

In [the Lean control](../../../Examples/RelationClients.lean), a bit can
match shades 0 through 2 or 1 through 3. Shade 1 matches both bits.
No decoder recovers the bit. Equality of two label functions would force
the two bits to have the same label, incorrectly relating bit 0 to
shade 3. `same` proves that direct comparison and the route through tone
allow exactly the same pairs of values. `gap` exhibits different legal
inputs. Only tone 0 could mediate state 0 and shade 0 and its limit is zero.

The two presentations use the same 9 operation entries, 9 limits and
26 relation entries for this positive comparison with the direct control.
Lean requires the typed primitive application, membership proof and
explicit binder addresses. Once these are supplied, `throughout` takes
two finite proofs and the shared theorem. The file uses named terms
and a command for each checked request. It adds eight entries to keep a
separately named failing control. This avoids author-written proof terms
for the supported claims. The decoder impossibility and equality of
relations still require separate proofs.

## What the three assessments changed

The [brief](relations-trial/brief.md) and initial reports concern a
frozen local snapshot before integration. The recorded snapshot hash
identifies the trial locally. Use the published files for replay.
All three assessments completed independently before synthesis. Served
model versions, effort settings, token attribution and model diversity
were not established.

* The [author](relations-trial/author.md) adapted a worked example to
  [an inventory dashboard](../../../experiments/theory-files/author.relations).
  The author specified the intended maximum operation and outcomes before
  writing the file. Six proofs replayed on the first draft, including a
  one-entry comparison change. This used 29 operation entries, 9 limits
  and 34 comparison entries. It measures guided editing. The author
  already knew the offending pair. The updated command now identifies
  the first failing arguments. Try `check gap dashboard 0 0 0 0`
  on that file. The selected zeros agree, but the maximum of (0,1)
  and that of (2,1) give incompatible outputs 1 and 2.
* The [contract challenge](relations-trial/contract.md) found that
  successful endpoint comparison can hide broken intermediate operations.
  Keep the two edge obligations. The report prompted the per-edge
  transport wording and separate proofs for transport and a specified
  middle pair. A command binding the particular displayed trace to
  evidence would be a stronger interface.
* The [alternative](relations-trial/alternative.md) uses overlapping
  sets of labels. A pair can share several explanations. The experimental
  expansion recovered every two-by-three matrix, but replay could
  only certify the expanded text. Test preservation of authored labels,
  edits affecting many pairs and empty sets before choosing another
  notation.

**Retain matrices as one small finite authoring option.** One cell
changes one pair. This property does not require the core language to
know about matrices or models. Large matrices and binary operations can
make checking expensive. A binary law can enumerate every pair of
two-argument rows. Check the cheaper shared-label case separately in
[#927](https://github.com/VladimirMarko/conaled/issues/927). For general
relations, first test a checked bridge from an alternative presentation,
then compare unseen edits and the evidence a client needs to retain.

The [overlap trial](overlap.md) now checks this expansion against both
files. A named group makes a broad edit convenient. Direct matrices
remain useful when an exception must affect just one pair.

For a claim that needs the particular middle input or output, use
[trace replay](traces.md). The original command still checks the
endpoints without binding the diagnostic witness.
