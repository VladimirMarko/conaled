# What can an author recover from running a program?

[Issue #975](https://github.com/VladimirMarko/conaled/issues/975)
has two answers. For an ordered list of successful results, one run
determines a canonical closed program at the [fold instance](observation.md).
To vary the type of answers and the operations for failure and choice,
collect an ordered tree and prove that the family respects related
interpretations. Retain the authored program when sharing or the
original construction matters.

## One answer type

The earlier existence proof lives in Prop. Instead of extracting its
witness, [Readback](../../../experiments/expressions/histories/Readback.lean)
runs the function with both events visible, starting at empty, and
reads off histories paired with result bits. For each pair it emits
the events in order and returns the bit. It offers those paths as
right-associated alternatives ending in failure. For instance, the
authored demo returns false along two paths, private then public,
and public alone. The representative retains both even if hiding
later identifies their histories.

* Running the reconstruction returns exactly the input list.
  Re-encoding it recovers the original function **if and only if**
  the function belongs to the authored generated class. This is
  equality for all updates, initial words, observers and final tails.
* Normalization fixes exactly the image of the list constructor and
  is idempotent. Two closed programs have the same normal form
  precisely when their encoded functions agree. Boolean comparison
  tests list equality. Changing order or removing a duplicate can
  change its answer.
* Comparison needs the membership argument to conclude equality of
  functions. Resetting the incoming history passes the empty-input
  comparison with a plain return. Reconstruction loses the reset.
  The earlier [distinct sources](../../../experiments/expressions/histories/Recovery.lean)
  also show why equal functions cannot identify a source.

## Changing the answer

[Uniform](../../../experiments/expressions/histories/Uniform.lean)
uses the same six authored operations. An author can now give one
construction for all carriers with a zero and a binary operation,
with no equations assumed. Each construction step must work at once
for all algebras. A bind chooses its continuation by the returned bit.
This supplies ordinary generation at each instance.

There is an equivalent semantic contract. Start with any relation
between answers that relates zeros and is closed under the two binary
operations. Pick any relation between histories preserved by both
pairs of updates. Whenever continuations send equal result bits and
related histories to related answers, running from related histories
must produce related answers. Induction on the six operations proves
this contract, including the bind case by relating continuations.

[ReadTree](../../../experiments/expressions/histories/ReadTree.lean)
proves the converse. Run once with dead nodes, success leaves labelled
by bit and full history, and ordered forks. To recover any target run,
relate each history to its replay from the target's initial state.
Relate each tree to its fold with the target zero, choice and observer
after replay. These two graphs satisfy the contract. Thus folding
recovers the entire family. Each leaf can itself be built by sequencing
events and a return. Dead nodes and forks use failure and choice.
This gives a construction proof for the recovered family. Observing a
realized tree gives that exact tree back. Consequently tree equality
characterizes equality of uniform families.

[Two controls](../../../experiments/expressions/histories/TreeControls.lean)
explain the extra obligations.

1. Returning false and offering that return alongside failure agree
   at the ordered fold. Both are built uniformly. Their trees differ.
   A list cannot recover this distinction even given uniformity.
2. Return the truth value of whether combining zero with itself gives
   zero. Each instance is a generated return. The free tree gives
   false and the Boolean algebra with left projection gives true,
   violating the fold relation. The example uses classical decision
   of equality to define this bad family. Neither recovery algorithm
   requires that decision.

The author can supply one shared construction proof or prove the
relational law directly. Independent instance proofs do less work
but cannot justify the change of answers in general. Lean still
provides the family, induction, relations, free tree and proofs.
No reader support for quantifying over all these algebras is assumed.

## Cost of listing outcomes

[ReadbackCost](../../../experiments/expressions/histories/ReadbackCost.lean)
binds a binary choice to a body that ignores its argument. The body
occurs once in the program. Both successes must be counted in the
ordered observation, even when identical. For depth `d` the theorems
give `4*d + 1` syntax nodes, `2^d` successes and `2*2^d + 1` nodes
after normalization. The executable counts include the final failure.

| Depth | Input nodes | List length | Normalized nodes |
|---:|---:|---:|---:|
| 0 | 1 | 1 | 3 |
| 1 | 5 | 2 | 5 |
| 2 | 9 | 4 | 9 |
| 5 | 21 | 32 | 65 |
| 10 | 41 | 1024 | 2049 |

Keeping the input shares the continuation syntactically and requires
the author or translator to supply that structure. Listing all
successes still costs at least the output length. The free tree keeps
forks but also unfolds binds. It gives no general compression guarantee.
Counting alone could reuse a count for identical subcomputations at
the price of losing histories and result bits. The separate
[compiler comparison](lowering.md) expands code even on a family
with just one success. These counts measure abstract nodes and list
entries, excluding allocation, runtime and proof checking.

## Replay

From the repository root, with the project environment active, run
the following in Bash. The generated module still relies on the
expression translator. Replay checks reproducibility. Lean checks
the resulting definitions and theorems.

```bash
set -eu
lake build Examples.ExpressionLibrary
d=experiments/expressions/histories
out=$(mktemp -d)
cat "$d/author/trial.forms" "$d/extension.forms" >"$out/Expanded.forms"
python3 scripts/forms.py emit "$out/Expanded.forms" >"$out/Expanded.lean"
python3 scripts/forms.py replay "$out/Expanded.forms" "$out/Expanded.lean"
cp "$d/alternatives/Branches.lean" "$d"/{Bridge,Correspondence,Recovery,Controls}.lean "$out/"
cp "$d"/{Readback,ReadbackCost,Uniform,ReadTree,TreeControls}.lean "$out/"
lake env bash -eu -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  cd "$1"
  for m in Branches Expanded Bridge Correspondence Recovery Controls \
      Readback ReadbackCost Uniform ReadTree TreeControls; do
    lean -EhasSorry -j1 -o "$m.olean" "$m.lean"
  done
' _ "$out"
```
