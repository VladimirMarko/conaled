# Which changes can this parser expose?

For the [pulse grammar](stream.md), exact parsing exposes the policy
on every word of zeroes, including the empty word. A reset on one is
invisible. The finite search returns a checked invariant for that claim.
After we add another way to parse words of length at least two, the
same search returns **01**. Both parsers now succeed there, one
chooses the left branch and the other the right.

Choose the observation before deciding whether to reuse a result.

| Question | Evidence |
|---|---|
| Can any exact parse or residual differ? | Compare the tags on accepted words of the fixed inner language. Supply a finite recognizer and prove its correspondence. |
| Can the policy report different tags if queried directly? | Use the recognizer that always accepts. This compares the tag at every prefix, including on rejected inputs. |
| Was this transition installed? | Inspect the selected implementation separately. Even the second test allows invisible extra state. |

## Why a finite check covers all budgets

[Monitor](../../../../experiments/expressions/visibility/Monitor.lean)
extends [Machine](../../../../Applications/Languages/Machines.lean) with an initial state and proves its fold agrees with `Machine.run`. It
runs the recognizer and the two policies on the same letters. A product
state is good when the recognizer rejects or the two tags agree. Initial
states count, and search continues through rejection. For instance the
wider grammar rejects **1** but accepts **10**.
[Orbit](../../../../experiments/expressions/visibility/Orbit.lean)
uses [finite generation](../../../../SquareKit/FiniteGeneration.lean)
with one unary operation per letter. Reading the
[explanation](../../../../SquareKit/FiniteExplanation.lean) from leaf
to root recovers an input in execution order. The search order can
affect the witness. There is no shortest-word requirement.

[Certificate](../../../../experiments/expressions/visibility/Certificate.lean)
returns a finite set or a word. Check a set by testing the start,
every report and closure under every letter. This check only needs a
finite alphabet and decidable equality of states. Check a word by
running the product from the start. The producer also needs finite
state spaces and complete enumerations to construct explanations.

[Residual](../../../../experiments/expressions/visibility/Residual.lean)
uses the [bounded test](../../../../experiments/expressions/stream/PolicyTest.lean)
at each budget. For the converse, take the budget to be the word
length. Equality for every residual query includes resumption at the
empty prefix, which recovers the entire trie. A failure gives a word
whose exact answers differ for any fitting budget. All of this uses
a **common inner trie** at each depth. Different splits, empty factors
or selected witnesses inside that trie require separate evidence.

## A policy for one grammar or for many

[PulseTest](../../../../experiments/expressions/visibility/PulseTest.lean)
proves both directions of recognition for the actual inner parser.
One direction reuses the original rejection argument. In the other
direction, factor a word of zeroes into singleton tokens and an empty
last token. The pulse machine counts the trailing zeroes modulo three,
choosing right at residue one. The alternative keeps its count on one.
The policies therefore agree on all accepted words. They disagree
as direct observers on **01**.

[Context](../../../../experiments/expressions/visibility/Context.lean)
allows arbitrary occurrences of that marked trie in an open indexed
fold, with arbitrary assignments to other leaves. It also exhibits a
machine with an extra toggling bit whose reported tags agree on all
words. To identify a selected implementation, retain evidence like
the original [inspection](../../../../experiments/expressions/stream/challenge/InspectPulse.lean)
and the source and installation correspondence it relies on.

Changing which inputs the policy sees or what counts as success is
a different problem. [Expand](../../../../experiments/expressions/visibility/Expand.lean)
adds a disjoint alternative carrying length evidence, prefers it on
long words and keeps the original parser on shorter words. The new
recognizer tracks the start, rejection after a lone one and permanent
acceptance. The separating word is computed by the search, then
used directly in a theorem about the two lookups.

## How much memory?

* With a separate inner parser, [three states are necessary](../../../../experiments/expressions/visibility/Minimum.lean)
  for a deterministic word monitor computing this tag on accepted
  inputs. The histories of zero, one and two zeroes are pairwise
  separated by stopping now or reading one more zero. The existing
  three-state pulse attains the bound and also works on the wider
  language. Its alternative fails there.
* When the output is rejection or a tag on the original language,
  [Remember](../../../../experiments/expressions/visibility/Remember.lean)
  proves a stable summary of the recognizer and pulse pair is least
  using [future observations](../../../../Applications/Incremental/Future.lean).
  There are four attainable summary values. Three distinguish the
  live residues. Every rejected history collapses into the fourth.
  Retaining a separate phase after rejection keeps too much.
  Retaining only the current answer loses the distinction between
  live phases zero and two. The next zero exposes it.

Neither bound counts the storage for the inner parse or its witnesses.

## Replay and work

Run the two [stream replays](stream.md) and save their printed output
directories as `base` and `challenge`. From the repository root run

```sh
bash experiments/expressions/visibility/replay.sh "$base" "$challenge"
```

[Costs](../../../../experiments/expressions/visibility/Costs.lean)
prints the product size, reachable count, checked Boolean result and
optional separating word. Its `report_ok` proves that a passing flag with
no witness covers every input, while a reported word fails the monitor.
The three preceding outputs are the two
policy comparisons and the wider grammar's witness.

| Grammar and change | Product | Reached | Certificate |
|---|---:|---:|---|
| Zeroes, omit reset | 18 | 12 | 12 states, 24 labelled transitions to check |
| Wider, omit reset | 27 | 11 | 01 |
| Zeroes, always choose right | 18 | 6 | Empty word |

These counts describe logical states and certificates. Generation
revisits old states during saturation. A failed check can require
another saturation for explanation, enumeration of candidate rows
and construction of evidence tables. The reporting probe also
computes the reachable count separately. A two-letter witness only
needs two product transitions and a report to verify. The earlier
[direct proof](../../../../experiments/expressions/stream/challenge/Invisible.lean)
avoids finite search altogether and allows infinite memory when
the transitions agree on zero. Use it when that hypothesis is
available. The four general modules here total 232 lines and 8,684
bytes by `wc -lc`, compared with 45 lines and 1,713 bytes in that
specific proof file. The new result also decides unrelated pairs
and supplies positive or negative evidence. It requires the
recognizer proof and leaves installation evidence to the caller.
