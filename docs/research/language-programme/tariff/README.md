# When should a compiler keep an argument?

A function calls its body twice on the same argument and combines the
answers. Compute the answer once, duplicate it on the stack and combine.
Should we also keep the argument while computing that first answer?

Consider an argument p built by combining x and y. The body combines
two reads of p, then combines the result with x seven more times.
Keeping p saves a call. But every read of x must reach past p to find
the older environment. Here that costs just enough to reverse the choice.

| How the compiler passes p | Instructions I | Primitive calls C | I + 2C | Extra frames | Logical values |
|---|---:|---:|---:|---:|---:|
| Substitute p at its uses | 104 | 11 | 126 | 9 | 13 |
| Retain the environment and p | 105 | 10 | 125 | 8 | 13 |
| Compile a source let for p | 108 | 10 | 128 | 8 | 13 |

These three policies finish with the same duplicate and primitive.
Every call already counts as an instruction. With a surcharge of one
the first two tie and the selector chooses substitution. With a
surcharge of two it chooses retention. Using source lets for both p
and the result takes 123 instructions and 10 calls. Interpreting the
handler directly on open code takes 231 and 18.

Keep the selector optional. A fixed policy needs no comparison, a
caller may know a cheaper representation, and a different target can
change the cost of reaching an older variable.

## What the author supplies

The [fork](../../../../experiments/expressions/tariff/fork.forms)
defines the handler and proves that it commutes with maps preserving
the binary operation, seed and body. It replaces the iteration section of
the [author program](../../../../experiments/expressions/law/author.forms).
The author keeps the package, proof projection, scoped program and
direct execution theorem. No new primitive or interpretation rule is
needed in the author language.

[Recovery](../../../../experiments/expressions/tariff/Fork.lean)
uses the existing law at the type of open code. For **any** handler
with that law, running its recovered recipe in this interpretation
yields exactly the same term as [direct interpretation](../../../../experiments/expressions/sharing/OrdinaryCore.lean).
The seed occupies an extra slot. Each body call places its argument
above the seed, weakening the body under its binder. Equality of terms
transports both the value and the existing instruction and call counts
when the same compiler is used. It says nothing about the work of
producing the term.

Sharing a result requires more. We check the actual recipe for two
identical calls. Each of the three replacement blocks has a separate
execution proof for arbitrary assignments, binary operations, tails
and saved values. The [nested client](../../../../experiments/expressions/tariff/Client.lean)
retains the outer seed, selects a policy for the inner fork and
duplicates the answer at each level. For every surcharge it agrees
with the original program on words and with the selected plan for
arbitrary operations. At zero surcharge it uses 41 instructions and
five calls. This is a hand-built client for the checked program.
The [source correspondence](../../../../experiments/expressions/law/LawClient.lean)
still assumes successful capture, checking and selection of the imported
project.

A [different lawful handler](../../../../experiments/expressions/tariff/mixed.forms)
uses the body once and the original seed once. The same client tree
still checks by the ordinary route. Its handler fails the fork shape
check. For seed 0 and a body returning 1 regardless of the argument,
the mixed result is 10 and the fork returns 11. Both preserve a saved
01. Even two calls can disagree. If the body appends 1 and the second
call takes the first result, the answer is 01011 instead of 0101.

[Demand](../../../../experiments/expressions/tariff/Demand.lean)
propagates seed use through a recipe. A negative answer proves
independence given a constant body when argument use is disabled.
A positive answer can overestimate demand. For the selected fork,
exact removal of the argument slot by restriction lets the compiler
omit the seed before asking for its code. The constant example takes
four instructions even with a delayed million-step seed producer.

## Choosing and paying for a policy

The [analysis](../../../../experiments/expressions/tariff/Tariff.lean)
accepts an arbitrary seed term and a flat body made from the argument,
older slots, projections from the original input and binary operations.
The body can refer into an arbitrarily deep context. An additional
local let inside it lies outside the selector. Substitution, retention
and binding remain available directly on general bodies.

Compute the seed price once. One traversal of the flat body produces
two prices. At an argument use, charge the full seed price under
substitution or one projection under retention. At an older variable
charge one extra projection under retention. Combine children by
adding eight instructions and one call. Retention also pays the seed
price plus four instructions, while a source let pays seven extra.
The final duplication and call cost two instructions.

`exact_price` relates all three forecasts to the emitted blocks at
every tail. `best` proves the two-way comparison minimizes I + wC
for every natural w among all three, since retention dominates the
source binding. When restriction finds the argument, `live_best` proves
the same bound for the emitted block. The preliminary
dead argument shortcut has its own semantic proof. No optimality claim
covers alternative layouts, effects, branches or the contents of a
primitive operation.

[Preparation](../../../../experiments/expressions/tariff/Prepare.lean)
counts structural visits separately from execution. The first column
below charges conversion from the flat body to ordinary syntax, one per
flat node. A fixed policy starting with the same flat input pays this
too. Discovery adds the following work.

* Visit ordinary body constructors until restriction finds the first
  argument, or until it succeeds. It can allocate a partial result.
  `scan_correct` checks the forecast of success or failure.
* On failure visit the flat nodes and each skipped binder on their
  outer variable paths, plus one seed walk with variable paths for
  size estimation and one without for calls. These counts exclude
  building the supplied seed, which all live policies need.
* Each binary body node computes two prices with four additions per
  price. At the root the two forecasts use two and five additions,
  respectively. Scoring uses two products, two additions and one
  comparison. Arithmetic on naturals and allocation are unpriced.
  The compiler constructs only the selected block.

| Seed and body | Flat nodes | Restriction, included in discovery | Discovery | Substitute | Retain | Bind |
|---|---:|---:|---:|---:|---:|---:|
| Combine x y, seven more x | 17 | 17 | 46 | 1303 | 1011 | 1051 |
| Eight locals, six older reads | 15 | 3 | 54 | 1847 | 1802 | 1840 |
| Combine x y, two argument reads | 3 | 3 | 18 | 183 | 108 | 148 |
| Project x, two argument reads | 3 | 3 | 10 | 43 | 48 | 68 |
| 32 shared doublings, two argument reads | 3 | 3 | 330 | 92363 | 45664 | 46772 |

The last three columns count left operands traversed by ordinary
program append, in cons cells. They include the compiler's internal
[assembly](../assembly.md), appending the suffix of retain, joining
the retained block to the body where applicable, and appending the
final two instructions. They exclude term traversal for substitution
and compilation. Substitution traverses the original body once and
the compiler then visits each substituted occurrence. These are
structural accounts, without a machine-time calibration or a claim
that the comparison pays for itself. For instance choosing retention
over fixed substitution saves one unit per run under I + 2C in the
first row. It also saves 292 append visits and adds 46 discovery visits.
The three units of work need separate prices.

## Controls and limits

[Trial](../../../../experiments/expressions/tariff/Trial.lean)
scans the actual typed programs. It reports the maximum number of
stack entries with an empty saved tail and separately the maximum
number of base positions across the accumulator and stack. Products
add their components, even when they alias. This measures logical
storage, without estimating object size, physical sharing or memory
allocated inside primitives.

* With six extra x reads the instruction counts tie at 94. With eight
  locals, combine the two newest to get p and associate to the right
  over p, third, fourth, p, fifth, sixth, seventh and eighth. Substitution
  takes 113 instructions and ten calls against 114 and nine. Both peak
  at seven frames. Logical values rise from 80 to 88 with retention.
* For two argument reads and a projected seed, substitution takes
  14 instructions against 18 with retention, both with two calls.
  For 32 shared doublings, substitution takes 1102 instructions and
  66 calls against 562 and 34. These are counts on code. Materializing
  words after that many doublings can be prohibitive.
* The [iteration comparison](../sharing/README.md) still checks 56
  versus 54 instructions for a held seed and an older lookup. At one
  iteration, expanding a duplicate takes 32 instructions and three calls,
  while source sharing takes 36 and two. Directly projecting x and
  appending two duplicate-and-call blocks takes six instructions and
  two calls. The same result holds on an arbitrary saved stack.
  A reversal within one menu can disappear when the menu changes.

## Design and replay

The [brief](brief.md) invited independent assessments of
[the contract](contract.md), [measurement](cost.md) and
[alternatives](alternatives.md). The comparisons support exact open
code recovery, a separate shape check and the two predicted reversals.
The program scan settles storage independently of hand estimates.
General graph sharing would also require a key that distinguishes the
arguments and their captured environments, a schedule and a retention
policy. Test it on nonadjacent repeats before expanding this selector.

Run `bash experiments/expressions/tariff/replay.sh` from the repository
root in the project shell. Inspect Trial.log and Client.log in the fork
directory under the printed evidence path. The comparison deliberately
constructs every candidate to check the predictions. Selection itself
only needs the prices. The replay rejects a stale tree, a changed
proof reference under unchanged source and a consumer silently taking
an equally typed proof. Consistently changing the selected proof passes.
Use `bash experiments/expressions/sharing/replay.sh` to repeat the
original iteration controls independently.
