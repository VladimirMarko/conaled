# Stream fusion for authored codata

Try fusion as a compiler interpretation of the [codata project](https://github.com/VladimirMarko/conaled/issues/1152).
Keep the author's equations, a machine that can pause, and the generated
loop independently observable. The most revealing test is to **zip two
filtered producers, then pause and resume while one side holds a value**.
It exercises a scheduling decision that a proof about lists can easily hide.

This assessment extends the [earlier finite study](graded-ownership-and-fusion.md)
at repository revision `ee31fe7b`. The experiment below is a proposal.
I inspected sources without rebuilding the external formalizations or
benchmarking their compilers.

The [held value trial](language-programme/projects/held.md) now proves
the exact match schedule, arbitrary resumption and a smaller hand-written
scheduler for the counter filters below. Derivation and generated code
inspection remain open.

## What cancels

[Coutts, Leshchinskiy and Stewart (2007), §§2–7](https://www.cs.tufts.edu/~nr/cs257/archive/duncan-coutts/stream-fusion.pdf)
represent a producer by private state, an initial state and one transition.

```text
S → Done | Skip S | Yield A S
```

Filter can reject one element and return control immediately. Zip can save
a left element while looking for its partner. A consuming left fold drives
the transitions. In a list pipeline, adjacent conversions through lists
can then disappear. Inlining, specialization and simplification still have
to remove the intermediate machinery. Nested producers can defeat that step.

Section 6 gives a precise failure of unconditional cancellation. In lazy
Haskell, converting an undefined stream through lists can expose a stream
constructor with undefined state. Forcing the outer constructor distinguishes
the two. Even total machines can differ in how many times they skip.

For a chosen observation D, require a local equation such as
`D (mapS f p) = map f (D p)`. Require each downstream operation to respect
the induced equivalence, or prove its own comparison to an independent
meaning. With list conversion, if `D (stream xs) = xs`, then
`D (stream (D p)) = D p`. This is enough to cancel under those consumers.
A step counter or an observer of the residual state needs a different proof.
The [parser trial](language-programme/projects/stream.md) already shows why
even an exact answer on every word can miss a required state transition.

## Which follow-ups change the design?

* [Coutts's thesis, ch. 3](https://ora.ox.ac.uk/objects/uuid%3Ab4971f57-2b94-4fdf-a5c0-98d6935a44da)
  develops the skipping case in a domain model where searching forever
  for the next element gives bottom. [Huffman in HOLCF](https://isa-afp.org/entries/Stream-Fusion.html)
  proves compatibility with equality of the resulting lazy lists.
  [Lochbihler and Maximova in HOL](https://isa-afp.org/entries/Stream_Fusion_Code.html)
  prove conversion laws for finite and coinductive lists and implement
  fusion in code preprocessing. The latter suggests a practical split
  between a proved vocabulary and a pass that selects its equations.
* [Mainland et al. (2013)](https://www.microsoft.com/en-us/research/publication/exploiting-vector-instructions-with-generalized-stream-fusion/)
  bundle multiple representations to accommodate operations such as
  append and SIMD processing. Give a block consumer a separate realization
  and prove agreement on element order and the final short block.
* [Reinders (2024)](https://pure.tudelft.nl/ws/portalfiles/portal/221833630/3677999.3678275.pdf)
  uses higher-order matching to expose a fusible form of `concatMap`.
  For our scoped language, try retaining the inner producer's binding
  structure through substitution before investing in recovering it later.
* [Robinson and Lippmeier (2017)](https://doi.org/10.1145/3131851.3131865)
  address networks with splits, joins and extensible operators. Use their
  scheduling problem as a second test when a shared producer has two
  consumers. Duplicating its computation may defeat a storage saving.
* [Kiselyov et al. (2017), Theorem 1](https://okmij.org/ftp/meta-programming/strymonas.pdf)
  stage stream composition to generate loops. Their guarantee about
  generated data structures has an exception for zipping two flat-mapped
  streams. This makes nested zip a useful later challenge for a compiler
  claiming complete elimination.

### What complete fusion buys

[Kiselyov, Kobayashi and Palladinos, version 2, §§3–4](https://arxiv.org/pdf/2412.15768v2)
give the most useful compiler design here. Interpret the combinators into
normal forms as the pipeline is built. Theorem 3.16 gives termination of
normalization, idempotence and weak equivalence under the Core side
conditions. In Proposition 3.12 inner parameters may depend on outer values
while the inner pipeline shape stays fixed. The discussion after the theorem
gives stronger equivalence for the fragment without zip. Start there.

The decisive qualification is Definition 3.7. An endless sequence of skips
counts as effectively ended under weak equivalence. Proposition 3.11 explicitly
identifies the generally noncomputable test in the set-theoretic construction.
The [Agda derivation of flatmapLinear](https://github.com/strymonas/strymonas-ocaml/blob/3e33fcbc01f91cec58edb3c5f7db1bde3683255c/lib/Derivation.agda#L1239-L1252)
takes a candidate linear step and [NoSkip evidence](https://github.com/strymonas/strymonas-ocaml/blob/3e33fcbc01f91cec58edb3c5f7db1bde3683255c/lib/Derivation.agda#L912-L942).
A terminating normalizer can generate a loop that searches forever.

Consider a producer that immediately ends and one that filters positive
values from endless zeroes. Both emit nothing. An observer asking whether
the search has finished can return yes for the first. For the second a
finite budget can return only a suspended search in this execution model.
Keep skips explicit or supply evidence of finite progress before hiding
them inside a total next-result operation.

## Reuse and limits in conaled

| Question | Existing evidence | Consequence for fusion |
|---|---|---|
| Can a consumer finish? | In Lean 4.35, `IterStep` and `Iterators.Productive` (installed `src/lean/Init/Data/Iterators/Basic.lean`, lines 224 and 876) allow termination or emission after finitely many skips. [Progress.Productive](../../Applications/Progress/Streams.lean) requires delivery of every finite length from the specified state. | Try Lean's iterator as an executable control. A finite iterator can satisfy the first property and fail the second. The existing Progress producer has no end transition. |
| What can we forget? | [SpineObservations](../../Applications/Progress/SpineObservations.lean) characterizes productivity by arbitrarily long observable prefixes. [SpineFilters](../../Applications/Progress/SpineFilters.lean) proves `filter_observations_fusion` for a semantic outer filter and an operational inner filter on a total coalgebra. | Equality of those observation ideals transfers productivity. It forgets transition counts. [Partial spines](../../SquareKit/PartialSpine/Zip.lean) distinguish unknown and completed ends, but this zip takes a total stream on one side. |
| Has work disappeared? | [ListFusion](../../Applications/Resources/ListFusion.lean) prices executed finite traversals and cells. [Guarded execution](../../SquareKit/GuardedStreamExecution.lean) proves emitted coefficients using retained history. | Count pending elements, history and recomputation too. Removing a list can leave the entire history live. [Lean's runtime guidance](https://lean-lang.org/doc/reference/latest/Iterators/Run-Time-Considerations/) gives no general elimination guarantee. |

## One experiment across the four issues

1. [#1153](https://github.com/VladimirMarko/conaled/issues/1153) and
   [#1154](https://github.com/VladimirMarko/conaled/issues/1154) can use two
   guarded counters starting at zero. Keep even values on the left and
   multiples of three on the right. Derive each next match from a bounded
   gap. Filtering arbitrary inputs has no such guarantee. Compare an
   author's change of the right period to four with the same change in
   ordinary Lean. Record new evidence, library preparation and edits.
2. For [#1155](https://github.com/VladimirMarko/conaled/issues/1155), drive
   left first. After yielding (0,0), hold 2 while the right rejects 1 and
   2. Suspend there. Resuming must produce (2,3) without rereading the left.
   A machine that drops 2 can shift all later pairs. Check the independent
   formula (2i,3i) for every zero-based index i, and relate residuals for
   every budget split. State whether a budget counts input pulls or target
   transitions. Compare schedules with a cost relation when they differ.
   Test a permanently rejecting side under fuel and an explicitly ended
   input separately. Keep this as a follow-up if the guarded trial suffices.
3. For [#1156](https://github.com/VladimirMarko/conaled/issues/1156), first
   recover a head and successor for every reachable state using progress.
   [ProductStreams](../../SquareKit/ProductStreams.lean) then supplies the
   stream interpretation by finality. Moving finality across settings
   requires its own comparison, as the [constant-sheaf failure](../../Examples/ConstantSheafStreams.lean)
   shows. The unique behavior map says nothing about the target loop's cost.

Keep [#774](https://github.com/VladimirMarko/conaled/issues/774) finite and
pure. Use its ordered outputs, effect-order control and execution-based
allocation and peak storage comparisons as the baseline. For the codata
trial, inspect generated code for surviving wrappers and buffers. Report
that evidence separately from semantic proofs. Defer a language primitive
until the library trial exposes a specific obstacle to authoring or reuse.
