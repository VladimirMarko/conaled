# Why do two interpretations force this pair?

[Issue #966](https://github.com/VladimirMarko/conaled/issues/966)
adds a [command](../../../scripts/Explain.lean) to the
[typed extractor](extraction.md). Ask about a particular pair in
the least comparison compatible with two interpretations. The answer
is a Lean module. Read the `answer` definition, then check the module
against the three input files.

## Replay

From the repository root in Bash, with the project environment active,

```bash
set -eu
lake build Examples.ExplanationReplay
out=$(mktemp -d)
d=experiments/interpretations/explanations
f=experiments/interpretations/turn.maps
explain() { lake env lean --run scripts/Explain.lean "$@"; }
explain "$f" "$f" "$d/turn.request" query >"$out/Binary.lean"
explain "$f" "$f" "$d/turn.request" cache >"$out/Again.lean"
cmp "$out/Binary.lean" "$out/Again.lean"
explain "$d/empty.maps" "$d/empty.maps" "$d/corner.request" query >"$out/Corner.lean"
explain "$d/constant.maps" "$d/small.maps" "$d/closed.request" query >"$out/Closed.lean"
sed 's/pair 0 1/pair 2 1/' "$d/closed.request" >"$out/absent.request"
explain "$d/constant.maps" "$d/small.maps" "$out/absent.request" cache >"$out/Absent.lean"
for m in Binary Corner Closed Absent; do
  lake env lean -EhasSorry -j1 "$out/$m.lean"
done
lake env lean --run "$d/Measure.lean" "$f" "$d/turn.request"
python3 scripts/test-explain.py
```

Keep the inputs at the paths captured in the proof. Each invocation
takes two [interpretation files](../../../Examples/InterpretationFile.lean),
one [request](../../../experiments/interpretations/explanations/turn.request)
and a search mode. Both jobs must have the same ordered source
vocabulary, including arities. Their particular program bodies may
differ. This question asks for a common program of our own choosing,
whereas [comparison](comparison.md) checks an existing shared program.

```
models basic changed
kind arbitrary
seeds 0:0 1:1 2:2 3:3
allow 0:0 1:1 2:2 3:3
pair 3 1
```

* Select the left and right models in that order. Use `arbitrary`
  for ordinary closure or `labels` to require a comparison expressible
  by equality of labels.
* Supply required inputs after `seeds` and permitted pairs after
  `allow`. Both lists may be empty. Repetitions have no effect.
  `allow all` removes the upper restriction. Give the disputed
  coordinates as two numbers on the final line.
* Use `query` for deferred producer lookup and `cache` to materialize
  intermediate entries. Both methods compute the closure. Neither
  stores data between invocations.

## Reading the answer

The binary example asks for exact equality on both inputs and outputs.
The result contains `@turn((#0,#1))`. Its variables refer to the
lexicographically sorted seed pairs, starting at index zero. The tree
also spells out the leaves (0,0) and (1,1). Applying the same binary
operation to those arguments yields 3 on the left and 1 on the right.
That result violates the upper bound.

| Claim | What the checked result establishes |
|---|---|
| program | The tree uses only seeds and source operations. The displayed term comes from that tree and delivers the disputed outputs. |
| corner | The pair is forced by label completion, and no common source term on related seed inputs delivers it. The tree permits a ternary rectangle step. |
| excluded | The pair is absent from the least comparison of the chosen kind. No common program produces it on those inputs. A larger comparison might still contain it. |

The flags describe the entire minimum relation. `fits` is true exactly
when some compatible comparison of the requested kind lies between the
seeds and the upper bound. `left` and `right` say whether every element
on that side appears in a pair of the minimum. They do not test whether
a larger comparison could supply missing coverage. Successful command
execution alone says nothing about those three policies.

* On the empty vocabulary the three corners force (0,1) under
  `labels` and the bound fails. Under `arbitrary` this pair is
  excluded and the bound holds.
* With sizes three and two and no seeds, the constant produces
  (0,1). Applying step gives (1,1). The pair (2,1) is impossible.
  The upper bound allows every pair, yet both coverage flags are
  false. Selecting the other right model can cover that side alone.

## Checking independently

[Decoding](../../../Examples/ExplanationTree.lean) verifies membership
of each seed and each symbol. Erasing the proofs and decoding again
returns the same tree. The [checker](../../../Examples/DisputedPair.lean)
replays the supplied tree or tests absence. It prefers a program
whenever one exists, even for a label request. `Dispute.sound` proves
the meaning of successful checks. `verified_discover` proves that both
extraction modes supply acceptable findings on every typed dispute.
The original [membership theorem](../../../SquareKit/FiniteGeneration.lean)
remains independent of the new code.

The [file proof](../../../Examples/ExplanationReplay.lean) checks the
parsed jobs, model names, seeds, allowed pairs, kind and disputed pair.
The generated module also proves exact text equalities via the shared
line reader. The kernel checks the supplied answer without running
the tree search. It still computes finite closure for the bound,
coverage, exclusion and label-only distinction. The proofs cover the
typed operations and the checked reading of these inputs. They give
no total resource bound for an external invocation, no proof of
printer correctness and no guarantee of a shortest explanation.

The [CLI tests](../../../scripts/test-explain.py) mutate the tree,
term display and permission flag. Changing a right operation image
invalidates replay and changes the recovered observation. Renaming
an unused model invalidates the old text proof even when a new proof
can use the same tree. Editing just the request also invalidates replay.
The reader reuses `NamedChoices.parts` on character lists. An initial
probe using optimized string splitting executed but failed kernel
reduction on the literal pair `0:0`.

## Measured work

The [manual control](../../../experiments/interpretations/explanations/Measure.lean)
supplies the same binary tree, display and three flags explicitly.
In one Lean interpreter process, 40 verifications of the supplied
answer after parsing took 55 ms total. Discovering, assessing and
verifying the answer 40 times took 211 ms with deferred lookup and
220 ms with materialization. Each run started afresh. This small
example offers no evidence that caching pays for itself across many
queries to one table.

In a separate prototype run, the two modes printed byte-identical
modules for the six cases below. Times include a fresh Lean process,
one worker and object output per replay with dependencies built.
Module sizes include temporary absolute paths and the source text
evidence. The printed binary answer carries the same three tree nodes
as the manual one. Its proof checks the same operations and flags
regardless of how those nodes were obtained.

| Case | Module bytes | Replay seconds |
|---|---:|---:|
| Binary | 3930 | 6.51 |
| Label corner | 1654 | 1.58 |
| Ordinary exclusion | 1551 | 1.57 |
| Constant | 2733 | 2.62 |
| Unary | 2785 | 2.62 |
| Unequal-size exclusion | 2683 | 2.60 |

The prototype used a short local import name. Emission took roughly
1.2 seconds per process. Other work was running. For a known small
answer, direct replay remains cheaper in this sample. Recovery removes
the requirement that the author find that answer first.
