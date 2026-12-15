# What can a library save, and what can inference save?

**Keep fold uniqueness as an ordinary library proof. Try optional argument
reconstruction on long equality chains.** The first saves a mathematical
step in a new proof. The second saves transcription when applying existing
proofs. Neither needs a change to the core. Both cost something to set up.
The measurements below are from one author's rehearsal, with access to the
earlier solutions. They measure source burden and checking, with no estimate
of time saved by a fresh author.

## Same theorem, two proofs

In the [semigroup project](../semigroups.md), fusion moves a map preserving
one binary operation to another through a tree fold. The original induction
proves the leaf equation by reflexivity. At a fork the author uses
preservation and combines two induction hypotheses by congruence, then
chains the equalities.

[Fold uniqueness](../../../../experiments/expressions/reuse/unique.forms)
says that any map out of trees which preserves forks and agrees with a
specified assignment on leaves equals the fold pointwise. It uses the
existing induction rule for arbitrary predicates. The
[alternative fusion proof](../../../../experiments/expressions/reuse/generators.forms)
applies it to the composite of the given map and the first fold. The fork
equation is the supplied law on folded children. The leaf equation is still
reflexive. This avoids the local induction, chain and congruence. The library
pays for those once.

Both routes keep the same operations, assignment, preservation hypothesis
and result. In particular they leave associativity at the point where
`factors` evaluates nonempty words. Neither the tree proof nor
[`recover`](../../../../experiments/expressions/finite/finite.forms) requires
it. The latter asks for reflection at just the left word and uses the same
preservation witness at two trees. See the
[nonassociative control](math.md#private-checks-at-d3760443).
The direct Lean comparison from #1022 also uses bundled maps, rewriting
and inference. Its total size cannot isolate these effects.

## Counts and setup

The [trial](../../../../experiments/expressions/reuse/trial.py) reads
`laws.forms`, `clients.forms` and the finite extension through `recover`.
It fixes the explicit proofs first, then substitutes
[shorter drafts](../../../../experiments/expressions/reuse/short.forms)
only for the specified bodies. Count identifiers including binder annotations
and every occurrence of `guess`. Count ASCII bytes after printing with one
space between fields and no indentation. Each cell gives identifiers / bytes.
Both mathematical routes have identical downstream bodies.

| Body | Explicit | Assisted | Arguments filled |
|---|---:|---:|---:|
| Fusion by induction | 145 / 531 | 119 / 453 | 5 |
| Fusion by uniqueness | 50 / 202 | 50 / 210 | 2 |
| Library predicate AtFold | 10 / 36 | 10 / 36 | 0 |
| Library theorem treeUnique | 82 / 306 | 76 / 304 | 5 |
| Factorization | 23 / 109 | 21 / 107 | 5 |
| Simultaneous substitution (commute) | 109 / 636 | 38 / 235 | 13 |
| Recover from a test | 105 / 600 | 41 / 252 | 23 |
| Changed evaluator by induction | 187 / 736 | 154 / 662 | 13 |
| Changed evaluator by uniqueness | 80 / 324 | 67 / 307 | 8 |
| Cancel an involution | 35 / 129 | 25 / 149 | 15 |

Charging both new declarations with their signatures and line endings,
the first complete project has these costs.

| Route | Explicit | Assisted |
|---|---:|---:|
| Induction | 2,139 / 11,540 | 1,976 / 10,711 |
| Uniqueness | 2,207 / 11,880 | 2,064 / 11,135 |

The 46 or 48 filled slots save no proof steps. In `recover`, 11 of
them cover the carriers and endpoints of two chains and one symmetry.
The remaining 12 cover two prefixes of fusion applications. Both trees,
the assignment, proof references, orientation and final use of reflection
are still written out. A shorter single use of fusion scarcely changes
`factors`. Spelling out five omission markers costs almost as much as
the inferred arguments.

## Rehearsal after freezing the first client

The first four projects passed before writing the
[change](../../../../experiments/expressions/reuse/changed.forms).
The trial driver grew to run the additional cases. After the trials
I added a proof comparing the two builds in Inspect. The inference
and checking algorithms stayed fixed. Replace the
first fold by an arbitrary evaluator w preserving forks. The leaf
assignment of the resulting fold now uses w on each leaf. Both proofs
need one more step, applying the map v to the fork law of w. The
uniqueness proof chains this with preservation by v and is done at
the fork. Induction still needs both child results and a second chain.

The direct assisted proof passed first time. In the other proof,
omitting all four initial arguments to the chain passed Lean but
failed at `change` against the explicit choice. The two outer endpoints
used `afterMap` where the author wrote nested applications of v and w.
Restoring just these two arguments succeeded. The replay retains this
failure. With both clients, charging the library once and comparing
only differences, uniqueness saves 39 identifiers and 72 bytes for
explicit proofs. With assistance it costs one extra identifier and
69 extra bytes. The common new statement and predicate cancel in
both comparisons. Additional reuse might change that balance.

The [unrelated client](../../../../experiments/expressions/reuse/distinct.forms)
defines its own law that a unary function applied twice returns its input.
To prove injectivity, apply the function to an equality and use the law
at both ends, once backwards. The first draft worked. Fold uniqueness has
no role. Fifteen markers made this short proof 20 bytes longer.

## What a successful check says

Use [ordinary forms](../../../../scripts/forms.py) independently.
The [optional command](../../../../experiments/expressions/reuse/assist.py)
reserves `guess` only in its own mode. Mark individual arguments of
applications inside proof bodies. Keep heads, statements and binder types
explicit. The driver uses a temporary imported name to mark holes in the
ordinary printer output and asks Lean to elaborate with placeholders.
[Suggest](../../../../experiments/expressions/reuse/Suggest.lean)
walks the installed proof and the draft together. It renders each missing
argument using visible globals, local names at the actual binder depth,
and applications. It fails on escaping variables, inaccessible constants
and unsupported terms such as lambdas. The driver writes `expanded.forms`,
translates it via the unmodified reader and compiles it afresh.

[Inspect](../../../../experiments/expressions/reuse/Inspect.lean)
loads the reference library first. It checks the proposed module and
ordinary module separately. On the entries read from each file,
[`inspect_sound`](../../../../experiments/expressions/reuse/Choice.lean)
proves two things together.

* The explicit entries have the same order, imports, declarations, types,
  definitions and proof structure as the draft except at the designated
  argument positions. A replacement can contain a whole expression.
* The explicit entries correspond to the supplied snapshot in the
  [#1021 sense](../correspondence.md). In particular a written proof
  has the resolved application tree, global references and bound
  occurrences checked against the installed body. Closed `compute`
  requests constrain the statement and presence of a proof.

The client [`same_proof`](../../../../experiments/expressions/reuse/Inspect.lean)
applies this theorem to both checks. For each explicit proof in the
expansion, both snapshots contain a body and the two bodies have the
same projected core expression. This comparison preserves positions
and resolved references while ignoring binder labels. It does not
cover the proof generated by a closed `compute` request.

There can be multiple valid fillings. The optional explicit reference
also checks the installed choices and equality of parsed entries. It
is an additional control when reproducing a prior proof. An author
without one can inspect the arguments log and expanded source.
Neither check equates human intent with type correctness.

The driver, reservation of `guess`, capture of files and environments,
and association with the invocation remain host responsibilities. The
theorem takes parsed entries and snapshots. It proves neither correctness
of Lean inference nor uniqueness of omitted arguments. Unlike the
[#1024 single-program receipt](../materialize.md), this runs comparisons
on live records without materializing a closed kernel proof for each
file. Neither approach establishes transitive dependency agreement.

## Controls, costs and decision

The replay duplicates the preservation assumption in `recover`.
Redirect only the second fusion to the new witness. Both Lean outputs
compile. The reference check fails at `recover` and passes on explicit
reselection. The old draft also rejects the consistently reselected
expansion and object without a reference. Omitting that law instead
leaves Lean unable to synthesize `user_law`. An omitted head is refused
on source line 2 before elaboration. The first failure names a declaration
for structural mismatches and a generated Lean location for inference
errors. Finding the exact argument can still take manual work.

On a warm local run with the same existing imports, fresh outputs and
one Lean thread, the first explicit projects took 1.4–1.5 seconds
each to compile and about 5 seconds each to check. For each assisted
project the proposal took about 1.4 seconds, extracting the arguments
2.3 seconds, ordinary compilation another 1.4 seconds and the two
checks about 10 seconds together. These are separate process wall
times including imports, excluding the common support build and audit.
The replay prints the raw timings and source counts. The added support
uses 98 lines of Python and 193 of Lean plus the comparison driver
and shell setup, reusing the existing reader. No new core rule, host
library theorem or declaration generator is needed for uniqueness.

The [design challenge](brief.md) led to three different checks.
[Mathematics](math.md) suggested a host adapter for one map against
a fold. The author proof above avoids adding that adapter. Its raw
formatted sizes differ from the normalized counts here.
[Elaboration](elab.md) found a successful broader inference with
changed terms. I also encountered an unavailable `FreeMagma.liftAux`
when omitting congruence endpoints and an inferred `foldNonempty`
where the reference selected `realize`. Keeping the final two
congruence endpoints and the map in `factors` explicit helped.
[Evaluation](evaluation.md) proposed charging setup and testing a
second witness. The change and cancellation trials test reuse by the
same author. They leave independent author performance open.

Keep the universal property available to authors who need to prove
different laws about tree evaluators. Preserve arbitrary predicates
and the direct induction route. The strongest case for assistance is
a repeated derivation where long terms can be recovered from
the chosen references in practice. Test user-defined abbreviations
for groups of omissions and better diagnostics before recommending
a surface convention. Retain independent replay.

## Replay

From the repository root run

```sh
bash experiments/expressions/reuse/replay.sh
```

The command prints its evidence directory. To try another draft with
an unused output path, pass `input.forms output` and optionally
`--reference original.forms` to the same script. Require exit status zero.
Intermediate files are retained on failure too. Replay a successful
expansion independently with

```sh
python3 scripts/forms.py replay output/expanded.forms output/ordinary/Project.lean --explicit
```
