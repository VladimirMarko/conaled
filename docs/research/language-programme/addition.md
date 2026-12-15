# When associativity pays for sharing

For the [nested author program](../../../experiments/expressions/law/author.forms),
an explicit associativity proof reduces the optimal order of growth in
binary calls from quadratic to **k log(k + 2)**. Here k is the number of
leaves in the author's count. A first-order compiler can exploit that law
without a new stack instruction. Keep the [unrestricted route](sharing/README.md)
for operations with no such proof.

## The step that changes

Start with (xy)(xy). Each of k outer steps takes its current value v,
computes (vx)(vx), then appends v another k times. Parentheses matter.
In the unrestricted compiler the inner loop associates every append to
the left. The [alternative](../../../experiments/expressions/addition/Binary.lean)
groups the k copies first, then joins once. The proof of `copies`
keeps an arbitrary left prefix so that no empty product is needed.
For k = 0 the two programs are definitionally equal.

To build a positive power, start with v. For each bit after the leading
one, square the current value using a let, then append v if the bit is
set. The old v stays in its slot. The `run` theorem requires the actual
binary operation to be associative. It computes the plan’s result for
every input pair and returns the saved stack unchanged. Taking the
operation to be x · y = x + 1 on naturals
separates the two implementations for **every k ≥ 2**. On zero inputs
the specialized program then returns 2 + 3k and the original returns
2 + k(k + 2).

The [installed comparison](../../../experiments/expressions/addition/InstalledFast.lean)
uses the author's selected handler and count, checks the exact nested
tree, and supplies the append law for lists. The theorem `installed_bound`
compares calls on the compiled stack with any binary-code competitor
matching the author’s run on the singleton pair. The unrestricted route
still compiles independently. Swapping the two arguments in the inner
body is valid syntax and fails the shape check. The compiler does not
infer the law or recognize arbitrary equivalent bodies. The source
capture and imported module association have the same trust boundary
as in the original trial.

## Price and lower bound

For k positive let h count bits after the leading one and u count the
ones among those bits. The [exact prices](../../../experiments/expressions/addition/Prices.lean)
hold on every saved stack.

| Route | Binary calls | Instructions |
|---|---:|---:|
| Unrestricted | 2 + k(2 + k) | 29 + k(36 + 18k) |
| Associative | 2 + k(3 + h + u) | 29 + k(45 + 17h + 9u) |

The function `bill` takes k − 1. With weights 1 and 0 it returns h.
With 1 and 1 it counts power calls. With 17 and 9 it counts the extra
instructions beyond reading a variable. For k = 0 both paths use two
calls and 29 instructions.

The [lower bound](../../../experiments/expressions/addition/Growth.lean)
tests **one** pair of distinct singleton lists. Length commutes with the
binary operation. By preservation of every first-order term we can
therefore run on lengths using addition. The output length starts at
4 and each outer step replaces L by (k + 2)L + 2. A binary call can at
most double the largest length reached. The proof takes a maximum over
all product components, including the entire environment of a let.
For every d with 2^d ≤ k + 2, even a program matching just this pair
needs at least 2 + kd calls. Taking the largest such d gives the claimed
order. The theorem `competitive` also bounds the positive-count
implementation by **three times** the cost of every such competitor.

This argument allows arbitrary intermediate products, projections,
duplication and lets. It relies on the single binary primitive. With a
primitive to replicate a word an arbitrary number of times at unit cost,
the doubling step would fail. The theorem makes no optimality claim for
instruction count, peak space or preparation.

## Measurements

[Run the generated instructions](../../../experiments/expressions/addition/CopyCost.lean)
with singleton lengths. At each append charge the length of the left
operand, as for traversing a persistent list. Each pair of columns below
shows unrestricted followed by specialized. These counts do not predict
physical allocation or the effect of destructive updates.

| k | Calls | Instructions | Left elements | Output length |
|---:|---:|---:|---:|---:|
| 0 | 2 / 2 | 29 / 29 | 3 / 3 | 4 |
| 1 | 5 / 5 | 83 / 74 | 22 / 22 | 14 |
| 2 | 10 / 10 | 173 / 153 | 167 / 119 | 74 |
| 3 | 17 / 17 | 299 / 242 | 1542 / 978 | 562 |
| 4 | 26 / 22 | 461 / 345 | 18247 / 7981 | 5702 |
| 8 | 82 / 50 | 1469 / 797 | 2158024727 / 516049385 | 422222222 |
| 16 | 290 / 114 | 5213 / 1837 | 4529820571699951675447 / 558873966638305726177 | 500045128044799860254 |

The installed runs at 1, 2 and 4 compare actual lists and include a
saved sentinel. Fully streaming the output still takes at least one
write per letter. A compact program is useful to consumers that can
work on a compressed representation, or can interpret it directly in a
smaller algebra such as lengths.

One local Lean interpreter trial timed emission, compilation and one
instruction count together, original first. At k = 4 the pair took
1.45 and 0.82 ms. At 16 it took 44.7 and 10.3 ms. These single samples
exclude startup, proof checking and execution. In the same pilot the
four shared experimental modules took about six seconds combined to
load, elaborate and check with their examples on warm dependencies.
The four-leaf project took about 1.5 seconds for the generated module
and 7.6 seconds for the separate source check before the installation
proofs. Use replay timings to assess a particular host. The growing
cost of repeated stack program assembly is tracked in #1047.

## What an author can check

For fixed k the [semigroup identity procedure](finite.md) checks that
the two expanded products have the same letters in order. A mismatch
gives a finite countermodel for the proposed identity. Expanding all
copies is already expensive here. The parametric proof uses a single
associativity hypothesis and induction. The identity procedure cannot
establish that a particular supplied operation satisfies that hypothesis.
For a finite enumerated carrier with decidable equality, exhaustive
testing of all triples suffices. For lists the author supplies the
library proof. A less restrictive set of laws might suffice for this
particular program.

[Compressed lookup](compressed/README.md) uses both compiled programs
on the sixteen-step client with an explicit network of shared words.

## Replay

From the repository root in the project shell run
`bash experiments/expressions/addition/replay.sh`. It runs the existing
sharing trial, prints both evidence directories, checks the new modules
and installs the specialization on three counts. It also expects a
rejection on the swapped program. The timing samples have no pass
threshold. The checked instruction and output controls are deterministic.
