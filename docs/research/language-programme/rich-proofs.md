# Bounded until in the restricted proof calculus

Adding bounded until to the Boolean monitors preserves the reversal.
In the [same calculus](subsystem.md#what-the-checker-accepts), RCA₀
proves that compactness for the larger grammar is equivalent to weak
König’s lemma. It proves compactness with a common bound on all row
widths. It cannot prove unrestricted compactness.

The [closed principles](../../../experiments/monitor-rca/RichPrinciples.lean)
use the old formula and proof types. The four positive theorems give
inhabited proof types via the [classical transfer](restricted.md).
A [small proof file](proof-file.md) exercises an explicit induction instance
and a set witness. Export of the classical proofs here remains open.

| Theorem | What has a derivation |
| --- | --- |
| `provision` | A pair of internal rich evaluator and width tables exists. |
| `agreement` | Rich and simple compactness are equivalent. |
| `reversal` | Rich compactness is equivalent to the binary tree path principle. |
| `uniform` | A single width bound suffices. It may itself be nonstandard. |

## Quantify the public tables first

The [existing queries](../../../experiments/monitor-rca/Windows.lean)
expect exactly two set slots beyond the row sequence. Putting the
simple evaluator and horizon there would force all clients to reindex
their inputs. Instead [`onTables`](../../../experiments/monitor-rca/RichTables.lean)
quantifies the two rich graphs first. A local test `admissible` asks
whether some simple pair supports both rich equations. The simple
slots disappear before entering the client. The closed sentence asserts
existence of an admissible total pair and requires its conclusion for
**every** such pair.

In any RCA₀ model the first conjunct holds by the earlier internal
recursions. `onTables_iff` identifies the second with quantification
over the actual four structures. Thus the language cannot win by
failing to supply a table. The two tables need not be unique on
irrelevant cells. The [query comparison](../../../experiments/monitor-rca/RichQueries.lean)
checks finite tests, individual candidate traces and bounds before and
after [expanding the rows](until.md), at the same witnesses.

## From equations to syntax

[Taking a code apart](../../../experiments/monitor-rca/RichCases.lean)
uses only pairing. Quantifying four numbers t, x, a and b visits every
code (t, (x, (a, b))) in the model. No induction over standard syntax
or new graph operation for projections is needed. Both equations
share one six-way dispatch. Its interpretation and its invariance
under the number quotient are proved once.

* The [read row](../../../experiments/monitor-rca/RichRead.lean) asks
  for an offset at most x where the right child succeeds, and checks
  the left child at every strictly earlier offset. Addition shifts the
  time before the existing cell lookup.
* The [width row](../../../experiments/monitor-rca/RichWidth.lean)
  names intermediate results of graph calls. Totality permits reading
  both children before choosing the applicable case.

Every number denotes a code. A noncanonical truth-table entry other
than one means false. Every tag above four selects until. The binary
sequence test remains in the window query. [Controls](../../../experiments/monitor-rca/RichControls.lean)
check the fallback width, rejection by two non-one entries, and
exclusion of the total zero evaluator by its negation equation.
In the computable model the same failing sequence can be compiled
row by row. Every finite test succeeds, every proposed computable
path fails, and each proposed width bound fails. Soundness rules out
a derivation of the unrestricted sentence.

## Author effort and replay

The author still chooses slots, writes each arithmetic row against the
semantic equations, and proves that the encoding has their meaning.
The shared dispatch and graph combinators supply the transfer rules
compositionally. The two row proofs select rules for simplification.
Neither repeats the row formula or reasons about representatives.
The three client formulas and their transfer proofs are reused unchanged.
The original semantic definitions and the new formulas still have
separate descriptions. A useful next test would let an author change
one temporal operator in one place and derive both presentations.

Use the [pinned replay](subsystem.md#replay). It compiles the original
modules and the seven added files from `RichCases` through `RichControls`
before the independent audit.
