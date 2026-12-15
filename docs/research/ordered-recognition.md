# Recognition after letter substitutions

[Trial #1132](https://github.com/VladimirMarko/conaled/issues/1132)
asks for the Boolean after initialization and each letter substitution.
The input is an executable [machine](../../Applications/Languages/Machines.lean)
on `Fin q`, a starting state and a list of letters. The caller provides the
state numbering and the costs of transition and acceptance. No enumeration
of letters or equality test on them is needed. A finite alphabet alone
would give no finite bound on states. As in
[ADR 0004](../adr/0004-convolution-and-languages.md), recognition carries no parse witness.

The tree wins on the long two-state trial with repeated early edits.
Keeping the states of a single run wins on late edits and on early
convergence. A scan wins on short words and when tables become too wide.

## The information lost at a boundary

Start at zero. Accept one. Use letters that keep, reset to zero, or toggle
the state. Keep and reset agree on zero. Prepend toggle and they disagree.
Reset also collapses both incoming states. Toggle then reset differs from
reset then toggle. Order matters and cancellation fails.

Even the whole word's function and the old letter can be insufficient for
repair. Reset followed by keep and reset followed by reset induce the same
constant function. Changing the first reset to toggle gives opposite
answers. Thus replacing the second keep by reset is invisible until the
first letter changes. The [checked controls](../../Examples/OrderedRecognition.lean)
compare both histories. An implementation could distinguish them by
rereading the word. Charge that access.

## Calculating the representation

For one letter a, tabulate s ↦ next(s,a). The empty word acts by identity.
For consecutive segments L,R the combined entry at s is R[L[s]]. Function
composition in reading order is associative. [`Table`](../../Applications/Incremental/Ordered/Tables.lean)
implements this monoid with a vector, extensionality and an entrywise
multiplication law. [Ordered summaries](../../Applications/Sequences/OrderedSummary.lean)
then supply concatenation. `segment` allows the new left result to index
the untouched right table. `accept_eq` inducts over the word and applies
the machine's nullable test to the final state. It works for every initial
state. No inverse, reachability assumption or minimality result enters.

A function closure also denotes the action. Composing a chain of closures
could still execute every letter when observed. Here the q entries are
computed at each node before observation. The root needs one table read.

* [Preparation](../../Applications/Incremental/Ordered/Fold.lean) borrows the
  [balanced builder](../../Applications/Incremental/WeightBuild.lean) with unit
  widths and no events. Annotate its shape with letters, lengths and monoid
  values. Discard the temporary cursor tree. `Represents` specifies every
  subtree, with order from the list it represents.
* [Repair](../../Applications/Incremental/Ordered/Edit.lean) compares the
  position to the left size and subtracts that size on a right turn.
  Retabulate the leaf and join back up the path. `Represents.replace`
  proves substitution, unchanged height and at most height minus one
  joins. `joins_le` bounds the next repair by 3⌈log₂ n⌉ joins after any
  prefix. The generic operation treats out-of-range edits like `List.set`.
  All workloads require in-range positions.
* [Stateful laws](../../Applications/Incremental/Stateful.lean) give
  initialization, invariant preservation and emitted replacements. Their
  [replay theorem](../../Applications/Incremental/Pass.lean) lifts the
  calculation to every finite history. `recognition` identifies that
  observation with `Machine.run`. The machine supplies no edit algorithm.
* [Suffix replay](../../Applications/Incremental/Ordered/Suffix.lean) uses
  a vector of n+1 states with the start at zero. The link at i asserts
  that applying letter i to state i yields state i+1. One substitution
  can initially break only its own link. Recompute forward until an old
  outgoing state matches, or the word ends. `fill_spec` proves restoration
  from the already correct prefix and, on warm runs, the links strictly
  past the break. A decreasing fuel of n−i suffices. `replay_valid` and
  `run_eq` give the next invariant and the fresh answer. This route needs
  decidable state equality.

The [list fold compiler](../../SquareKit/ListFoldCompiler.lean) separates
iteration and a final operation but starts from a first-order body.
An arbitrary machine supplies executable functions. It need not supply
that syntax or an interpretation on all states as a table. The
[tree cache](../../Applications/Resources/TreeCache.lean) accounts for
reading children and combining a decorated binary node. It leaves the
letter-to-table map, split by rank and width of the summary to its caller.
The trial reuses ordered multiplication, shape construction and replay
laws, then supplies the table and path implementation separately.

## Transfer to matching pairs

Use the same tree with addition as monoid and a product of counts as the
letter measure. In [`update_pairs`](../../Examples/OrderedRecognition.lean)
the caller supplies a legal profile, a key and a signed change with legal
result. In fixed key order the tree's replacement at that rank gives the
fresh ordered pair count by [enumeration](../../Applications/Incremental/Matching/Bags.lean).
The client still obtains the old counts and constructs the new row.
Grouping, batch legality and finding keys in [#1131](matching-pairs.md)
remain separate. A per-key difference and total can avoid the tree path
there. The equal-table counterexample rules out the analogous shortcut from
the whole effect, position and old and new letters here.

## Replay

From the [development shell](../../README.md#development-environment)
run `lake build Examples.RecognitionWork` and pass this input to
`lake env lean --stdin`.

```lean
import Examples.RecognitionWork
#eval Examples.RecognitionWork.display
```

[The driver](../../Examples/RecognitionWork.lean) checks all three executions
against `Machine.run` initially and after every edit. Its fresh route uses
a vector fold proved equal to the run. The driver shares an updated vector
between fresh and suffix for comparison, charging each independently. The
tree sees only the initial list and edit stream.
The harness binds the length once for bounds checks and vector indices.
A vector also carries this length. The tree computes its own sizes.
Harness checks and length measurement, list conversions for the reference,
counters and printing are excluded.

```text
histories 28404
empty [0, 2, 0, 0, 0, 0, 0] [1, 2] [2, 4, 8]
expose [2, 2, 2, 2, 3, 2, 0] [15, 14] [24, 42, 79]
short [16, 2, 32, 128, 512, 0, 16] [605, 382] [1186, 3316, 2393]
early [256, 2, 32, 256, 8192, 0, 16] [2077, 1598] [17506, 51076, 8985]
late [256, 2, 32, 256, 32, 0, 16] [2077, 1598] [17506, 2116, 8985]
reset [256, 2, 32, 256, 64, 32, 0] [2077, 1598] [17506, 2276, 8985]
noop [256, 2, 32, 256, 32, 32, 0] [2077, 1598] [17506, 2084, 8985]
two [256, 2, 32, 256, 8192, 0, 17] [2077, 1598] [17506, 51076, 8985]
eight [256, 8, 32, 256, 8192, 0, 17] [8209, 6392] [17506, 51076, 21639]
wide [256, 32, 32, 256, 8192, 0, 17] [32737, 25568] [17506, 51076, 72255]
short8 [16, 8, 32, 128, 512, 0, 17] [2321, 1528] [1186, 3316, 5543]
```

The first line counts all two-edit histories on words of lengths one through
four over the three letters, for toggle and the counter modulo three. This
includes repeated positions and no-ops. The remaining lines are cost trials.
The first list gives length n, states q, edits E, tree repair joins J,
replayed letters S, early matches C and accepting observations. Next come
table entry reads and writes over the full horizon, then estimated events
for fresh, suffix and tree including preparation. Empty and expose are
the initial-only and two-edit controls. The remaining rows alternate
advance and keep 16 times at one position, starting with all keep, except
that reset fixes the second letter at reset and noop always writes keep.
Late edits the last letter, the rest the first. The last four rows replace
toggle by a counter modulo q, accepting zero. Reset still sets zero.
The client need not know the next edit ahead of time.

## Costs and choice

These are logical events calculated from executed branch counts. Only
the representation, semantic laws and stated path and stop bounds are
proved. Charge one per letter or table access, state transition, state
equality test, nullable test, output or specified node operation. Assume constant
time for indexing, machine operations and word-size indices. Count reads
and writes separately. Ignore allocation overhead, loop counters, proofs,
input delivery and dispatch common to all commands.

Write O = E+1 for observations and j = max(n−1,0) for initial joins.

* Fresh builds a vector for 2n list reads and vector writes combined.
  Charge E indexed letter writes, 2nO letter reads and transitions combined,
  and 2O tests and output events.
* Suffix pays the same 2n and E. Replicate the start state n+1 times.
  Cold fill spends 4n on current state and letter reads, transition and
  next state write. Warm fill also reads the old next state and compares
  it, skipping the write on convergence, for 6S−C. Final state access,
  nullable and output cost 3O.
* The tree pays 3n for two length traversals and consuming the input.
  Charge three events per shape node for temporary construction,
  annotation traversal and final construction, with max(1,n+j) nodes.
  Temporary construction includes the cursor count. Width, event metadata,
  fuel and split arithmetic are excluded. The additional j size additions
  compute the final segment sizes during annotation. Each edit uses two
  leaf events, a visit including the zero-index test and a replacement.
  Each ancestor costs eight structural
  events for descent, left size access, comparison, an allowance for right
  offset adjustment, two child accesses, size addition and reconstruction.
  Nullable and delivery cost 2O.
* In addition the tree calls next q(n+E) times for leaves. Each join
  reads two entries and writes one per state. Table reads total 2q(j+J)+O.
  Writes total q(max(1,n)+E+j+J), including the identity for the empty
  observation. No-op edits retabulate. No equality of whole tables is tested.

At 256 letters, two states and repeated head edits that never converge,
fresh costs 1,026 initially and 515 per edit. The tree costs 5,113 initially
and 121 per edit, winning from edit 11. With eight states it costs 12,775
and 277, winning from edit 50. With 32 states it pays 901 per edit and
loses even without setup. Each late edit takes one replayed letter.
A reset just after the first position restores equality in two. Either
case favors suffix replay under this tariff.

Fresh keeps n letters. Suffix adds n+1 states. The nonempty tree retains
n letters, j sizes and q(n+j) entries, plus node headers and child references.
Construction temporarily retains the cursor shape. A substitution allocates
at most one path of new nodes and their tables, leaving siblings available
by reference. The empty tree can construct its identity on observation.
Stack depth for structural tree calls is bounded by height. Vector writes
are logical writes. Copying a shared word adds n cells per copy for fresh
or suffix. Copying a shared prefix vector adds n+1 cells per copy. Keeping
old versions live changes these costs. The trials measure neither physical
copying nor elapsed time.

[Amarilli, Jachiet and Paperman](https://arxiv.org/pdf/2102.07728v2#page=3)
study a fixed regular language on a unit-cost RAM with logarithmic words.
They allow linear preprocessing and analyze worst-case update and query
time, including [faster representations than a binary monoid tree](https://arxiv.org/pdf/2102.07728v2#page=6).
Here q varies independently and can include redundant states. The tree
performs work proportional to q per level and exposes its whole transition
table internally. This gives no language-specific lower bound. A compact
multiplication table of reachable effects, or a minimized machine, could
change the measured crossover if its preparation fits the same horizon.
