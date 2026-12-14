# Monitor compactness in models of weak arithmetic

**The strength depends on whether the windows share a bound.**
For a sequence of tests built from the current bit, negation,
conjunction and next, suppose each finite group has a satisfying window.
One trace satisfying all tests exists under weak König’s lemma (WKL),
and the general assertion implies WKL. A common bound on window lengths
removes the WKL hypothesis. The
[counterexample](../../../experiments/monitor-rca/Countermodel.lean)
gives a sequence with a computable graph, unbounded horizons and
solutions to every finite group, with no computable common trace.

For [#911](https://github.com/VladimirMarko/conaled/issues/911) these
are **Lean-checked metatheorems**. The [equivalence](../../../experiments/monitor-rca/Reversal.lean)
and [bounded case](../../../experiments/monitor-rca/Instances.lean)
quantify over arbitrary RCA₀ models, including those with nonstandard
numbers. The later [restricted proof transfer](restricted.md) proves
that a derivation exists in the deep calculus. The [host comparison](../../../experiments/monitor-rca/Bridge.lean)
separately specializes to the natural numbers with every set available.
The [closed sentences](sentences.md) now give a concrete instance of the
soundness obstruction below and both positive validity statements.

## What the checker accepts

Use the pinned revmat [model and schemes](https://github.com/flgrubm/revmat/blob/5e25cc92773cd1e54ceca1b32a0372769a763bfa/ReverseMath/Theories/Basic.lean).
The two sorts are numbers in a discretely ordered commutative semiring
with least element (Foundation’s PA⁻) and a specified collection of sets
of those numbers. Use Σ⁰₁ induction and Δ⁰₁ comprehension with parameters
of both sorts. A predicate used for Δ⁰₁ comprehension must have both a
Σ⁰₁ and a Π⁰₁ definition on the model. The
[corresponding syntax](https://github.com/flgrubm/revmat/blob/5e25cc92773cd1e54ceca1b32a0372769a763bfa/ReverseMath/Deduction/Axioms.lean)
uses universal closures, with equivalence of the two definitions as
a premise of each comprehension instance.

The [proof calculus](https://github.com/flgrubm/revmat/blob/5e25cc92773cd1e54ceca1b32a0372769a763bfa/ReverseMath/Deduction/Calculus.lean)
also restricts comprehension in the logic to bounded formulas.
Lean checks inhabitants of the derivation relation. The theorem
`rca₀_sound` takes such a proof to validity. We use it only in this
direction. By `obstruction`, any sentence whose truth in the computable
model implies unrestricted simple compactness there cannot have
such a proof. This implication is conditional on the interpretation
of the sentence. The failure of compactness itself is unconditional
in that model, using the upstream
[separation theorem](https://github.com/flgrubm/revmat/blob/5e25cc92773cd1e54ceca1b32a0372769a763bfa/ReverseMath/OmegaModel/Separation.lean).

For simple codes the [sentence comparison](sentences.md) proves the
interpretations and rules out a proof of unrestricted compactness.
The [restricted proof transfer](restricted.md) gives derivations
in the sense of nonempty proof types for the reversal and fixed bound.
Checking an external proof file and representing its
checker by arithmetic formulas are further obligations for
[#761](https://github.com/VladimirMarko/conaled/issues/761).

## Internal computation

Every use of “finite” in the reductions refers to a number of the
model. A word is a number coding a finite graph of positions and bits.
Sequence inclusion is the prefix relation. A trace X is a set, with
membership meaning one. A function F must have its graph of pairs
`(i,F(i))` in the model. For a given y, the question whether
some pair `(i,y)` belongs to the graph is a Σ⁰₁ predicate. Collecting
all such y into a range set in the model would require a separate
comprehension argument. Neither reduction forms that set.
`reversal_fun` checks the result with paths given by total function
graphs as well.

[Formula codes](../../../experiments/monitor-rca/Syntax.lean) use the
arithmetic library's pairing with inverses. Every number has a reading.

| Code | Test | Horizon |
|---|---|---|
| 0 | Current bit | 0 |
| 1 + pair(0,x) | Negate x | h(x) |
| 1 + pair(x+1,0) | Next x | h(x)+1 |
| 1 + pair(x+1,y+1) | Both x and y | max(h(x),h(y)) |

The width is the horizon plus one. All child codes decrease. For the
evaluation graph, address a cell by pairing its formula with the word
and **remaining** length. Advancing the offset then decreases one
component while the formula decreases. The next row can therefore
read an earlier cell. Only fitting windows use the computed answers.
`horizon_eq` and `agreement` give independence from the chosen graphs,
including after extending a word.

| Needed operation | Internal justification |
|---|---|
| Compute horizons, evaluation and word decoding | [History recursion](https://github.com/flgrubm/revmat/blob/5e25cc92773cd1e54ceca1b32a0372769a763bfa/ReverseMath/RCA0/Functions.lean) builds finite records by Σ⁰₁ induction. Each new entry uses earlier projections. The resulting function has a graph in the model. |
| Restrict or pad a word, construct a segment of X | Restriction of a finite graph, or `exists_seq` on a definable entry function. No family of freely chosen words is needed. |
| Show a computation is local | Strong induction on the code, with offsets bounded by input length. The induction formula has checked Σ⁰₁ definability. |
| Compute the least window for m tests | `widths` applies Σ⁰₁ bounding to the m horizon queries, then least number and graph comprehension. `exact_windows` trims excess input and handles m = 0. |
| Form the test relation, tree and forbidden sequence | `rows_mem`, `forward` and `forbidden_mem` use definability with the given graph or tree as a set parameter. The upstream `rm_definability` tactic supplies checked side conditions. |

## Why the reductions work

In the [testing tree](../../../experiments/monitor-rca/Monitor.lean),
at level n require the first n rows to pass. A row is deferred while
its window is too short. On restriction some requirements disappear
and the remaining answers agree. The witness for group n can be
trimmed or padded to that level. Apply WKL once. For a prefix of
length n and row i, revisit the path at level max(n,i+1) and restrict.
In particular, at the row's exact width the answer is positive.

Conversely the [dense enumeration](../../../experiments/monitor-rca/Dense.lean)
starts with the empty word and adds bit b in front of word n at index
2n+b+1. `Dense.covers` grows codes for successive suffixes.
`Dense.injective` and `Dense.encoder` give an inverse graph on binary
words, extended by zero elsewhere. Generate a matching formula in
the same recursion. A trailing tautology consumes one cell, so a word
of length k has a match of width k+1, even at the root.

Emit a tautology for tree members and negate the match for nonmembers.
A tree node at the least sufficient length passes the whole finite
group by prefix closure. Given a common trace, take its prefix of any
requested length and inspect that word's row. If the prefix were
missing, the longer segment witnessing that row would both extend
and fail to extend the prefix.

For the common bound B, `survivor` already gives a length-B word
passing every row with deferred tests allowed. Otherwise every
candidate fails at some index. Binary word codes of that length have
an internal upper bound. Collect failure indices by Σ⁰₁ bounding,
treating noncandidates vacuously. A sufficiently high passing level
restricts to a word contradicting its assigned failure. When all
widths fit, the survivor remains good under extension, and Δ⁰₁
comprehension gives its zero-padded trace. No infinite path was chosen.

## Agreement and consequences for language design

The replay compiles the original [monitor](../../../SquareKit/Temporal/Monitor.lean)
and [compactness proof](../../../SquareKit/Temporal/Compactness.lean)
unchanged with the comparison. In the full model, `encode` and `decode`
cover every simple formula and every code. `horizon` and `sat` compare
individual observations. `finite_iff` compares actual monitor verdicts
via the existing finite-window theorem, `trace_iff` compares each
infinite answer and `full_iff` compares both statements. `dense_word`,
`word_encoder` and `forbidden_tests` compare even the enumeration and
the generated syntax. `forbidden_common` recovers the original path
predicate. External choice used to assemble codes of arbitrary host
sequences here gives no extra sets to the weak models above.

For an author defining a new logic, a useful library service would
derive or request evidence for graph formation and admissible induction
at each recursive definition. Here the crucial manual design was the
decreasing address of the evaluation cell. A procedure that silently
takes the range of a sequence or supplies a path would change the
strength required. Keep the distinction visible when presenting
proofs and compilation requests. A common satisfying trace is an
existence result with no uniform executable selector.

[The full Boolean monitor experiment](until.md) extends these results
to two-bit predicates and bounded until. It proves agreement of direct
and expanded evaluation and counts the repeated syntax.

## Replay

This isolated experiment uses revmat's Lean 4.36.0. The repository
toolchain stays at 4.35.0. From the project shell, use a fresh directory
or reuse a clean pinned checkout. The initial dependency download can
be substantial.

```sh
work=$(mktemp -d)
export ELAN_HOME="$work/elan"
git clone https://github.com/flgrubm/revmat "$work/revmat"
git -C "$work/revmat" checkout --detach 5e25cc92773cd1e54ceca1b32a0372769a763bfa
(
  cd "$work/revmat"
  elan toolchain install leanprover/lean4:v4.36.0
  lake exe cache get
  LAKE_CONFIG=lake-cache.toml lake cache get --service ffl \
    --repo FormalizedFormalLogic/Foundation --package Foundation
)
bash experiments/monitor-rca/replay.sh "$work/revmat"
```

The [driver](../../../experiments/monitor-rca/replay.sh) builds the needed
imports, checks each module and runs the repository proof audit in
a fresh temporary directory. The driver checks the revmat revision
and clean source tree. The external Lake environment, dependencies
and caches remain separate trust inputs. The audit covers all local
logical declarations and their transitive axiom dependencies. It does
not establish the mathematical strength of a proof.
