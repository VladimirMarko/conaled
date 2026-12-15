# Sharing a scoped iteration before expansion

Keep the [ordinary author program](../../../../experiments/expressions/law/author.forms)
and [direct lowering](../law/README.md). For this iterator, the compiler can
use a typed local binding at each step and avoid building the expanded
binary term. No change to the author language is needed. The first
duplication already saves a binary call, but costs four more stack
instructions. The choice of observation matters.

## What is recovered

The [original reader](../../../../experiments/expressions/family/ReadPlan.lean)
checks the declaration table against the supplied capture and selects a tree.
The [law consumer](../../../../experiments/expressions/law/Recovered.lean)
checks the resolved application to the chosen handler and proof. A different
handler can also satisfy naturality. The extra
[iteration theorem](../../../../experiments/expressions/law/Iteration.lean)
identifies the actual recipe by folding the author's tree. For k leaves it
has k body nodes over one pair of seeds. The
[installed client](../../../../experiments/expressions/sharing/InstalledShare.lean)
requires the active handler's quotation to equal this recipe. Keeping two
leaves in the named count while switching the handler **and its proof**
to one leaf passes the law check and fails this equation.

The emitter consumes the selected program and the leaf count. The proof
keeps the direct route's exact lowering and relates the new code by
execution for every word pair and saved stack. The two instruction streams
can differ. As in the original experiment, the host supplies the capture
and the link between the selected tree and the imported module. No
independent kernel replay of this dependency graph is claimed.

## How the compiler keeps a slot

The [emitter](../../../../experiments/expressions/sharing/Emit.lean)
assigns one environment field to each enclosing local, with both inputs
at the base. The initial pair uses
[sharePair](../../../../Applications/Resources/FirstOrderSharing.lean).
Each subsequent application binds the preceding computation and runs the
same open body over the extended environment. In particular, an earlier
slot is still available at its original depth. This argument works for
any pure total binary operation. It needs no associativity or comparison
of primitive functions.

The selective version first checks whether the emitted body can be
[restricted](../../../../SquareKit/FirstOrderRestriction.lean) to the
outer context. Restriction succeeds exactly on syntactic weakenings.
When the count is positive the last application of such a body suffices.
The seed is passed as a thunk, so the successful branch skips construction
of its code as well. At zero the initial pair is the result. Zero is a
family test since every authored count tree has a leaf. Checking for a
syntactic use is conservative. A program can ignore an argument by an
equation, or use it only on an untaken branch. [#1007](../correlation.md)
illustrates why a branch would require path information and a decision
about observable guard attempts. Skipping effects or changing demand
requires its own semantic argument.

## What can and cannot be improved

The [loop prices](../../../../experiments/expressions/sharing/Price.lean)
charge the seed once and one initial call, then k times the body's calls.
Under the [stack instruction tariff](../../../../Applications/Stack/Measured.lean),
a [compiled let](../../../../Applications/Stack/Uniform.lean) adds seven
instructions for pairing the environment with the computed argument.
Pairing the two reads adds another seven, the reads two and the primitive
one. The initial overhead is therefore 17. Each later application adds
seven plus the body's instructions. Both prices include the compiled code
on arbitrary saved stack shapes. A primitive can do unbounded work.

| Program | k | Direct calls | Shared calls | Direct instructions | Shared instructions |
|---|---:|---:|---:|---:|---:|
| Duplicate | 1 | 3 | 2 | 32 | 36 |
| Duplicate | 2 | 7 | 3 | 72 | 53 |
| Nested | 1 | 13 | 5 | 132 | 83 |
| Nested | 2 | 73 | 10 | 732 | 173 |

[Controls](../../../../experiments/expressions/sharing/Controls.lean)
give the following exact counts. Either policy emits 1 + k calls and
19 + 17k instructions for duplication. The nested example needs
2 + k(2 + k) calls and 29 + k(36 + 18k) instructions. Swapping the two
equal-typed slots in the inner join at k = 1 keeps both tariffs and the
output on equal singleton words. At inputs 0 and 1 it changes
01010010100101 to 01010101001010. With a discarded duplicating computation
and k = 2, eager compilation still uses four calls. Selective compilation
just reads the second input.

There is a reason the nested count is quadratic. Interpret a binary call
on x and y as x + 1. Starting at zero, even with lets, the maximum
natural number in an environment can increase by at most one per call.
The [rank proof](../../../../experiments/expressions/sharing/Bounds.lean)
works for every first-order term over the binary signature. In the nested
program the seed contributes two and each outer step adds two plus k.
Consequently the shared number of calls is optimal among such terms
preserving even this one test. The same argument gives 1 + k on duplication.
This bound concerns binary calls in the indicated target. The witness
operation fails associativity. In a semigroup the inner sequence of k
copies of the older value can use [repeated squaring](../addition.md).

## Design decision

The [brief](brief.md) and independent [fidelity](fidelity.md),
[cost](cost.md) and [alternatives](alternatives.md) assessments concern
the initial prototype against 8b0c6150. Their filenames refer to the
original probes. The final proofs combine the rank and attainment arguments
in Bounds and the two policy comparisons in Controls.

* Keep the specialized loop for the installed handler. Its count follows
  from the actual quotation. The separate large run loads the iteration
  proof without importing the direct benchmark. Exact selection,
  preservation and growth are distinct obligations.
* Retain the broader [ordinary interpretation](../../../../experiments/expressions/sharing/OrdinaryCore.lean)
  as a checked comparison. It binds the seed, then interprets the author's
  handler directly on open code, translating a body application to a let.
  The existing law transports evaluation and costs. At two iterations
  this route matches 53 instructions on duplication but takes 56 instead
  of 54 when reading an older slot. Keeping the seed adds a projection.
  A fork can still compute the same body twice. The [fork comparison](../tariff/README.md) tests
  demand analysis and shares the repeated result.
* Keep preparation and execution separate. The
  [independent transcription](work/cost/count.py) reconstructs the
  instruction sequences, checks output lengths on two unequal lengths
  and models list visits by program concatenation. It agrees with the
  four small rows. For duplication, each new let appends a growing
  prefix, so preparation can take quadratic list traversal for linearly
  many instructions. The [assembly experiment](../assembly.md) counts
  those visits and removes them.

The reader can itself expand repeated references to named definitions.
The trial holds that program fixed when increasing the count. Quoting
the iterator builds a linear recipe. Direct open lowering uses a previous
term twice per step. Host pointers may share it, but ordinary compilation
traverses both occurrences. The new emitter reuses an open body and the
ordinary compiler still traverses each occurrence in the resulting lets.
No physical allocation or wall-clock bound follows.

## Reproduce

Run in the repository development shell. The small baseline executes
both ordinary routes. The second script is independent of that run.

```sh
bash experiments/expressions/law/replay.sh
bash experiments/expressions/sharing/replay.sh
python3 docs/research/language-programme/sharing/work/cost/count.py
```

[Sharing replay](../../../../experiments/expressions/sharing/replay.sh)
prints its evidence directory and times checking generated Lean, reading,
proof checking and the final measured client separately. The cost columns
are leaf count, selective calls and instructions, eager calls and
instructions, and output length. The order lines use inputs 0,1 then
0,0. The old benchmark executes only on the small baseline.

The large author file has 64 leaves in a balanced count tree. The
unexpanded recipe has 67 nodes. Its direct call count would be 2⁶⁵ − 1.
Both policies run the compiled stack program with an empty first input
and a saved sentinel, checking 65 calls and 1,107 instructions. A nonempty
first input would make the result itself exponentially large. These
costs exclude word copying. Checking the source and proving the
correspondence are separate from executing it.

In the local rehearsal the two-leaf and 64-leaf duplicate sources
occupied 9,011 and 11,242 bytes. Their generated Lean files occupied
49,356 and 64,729 bytes. Both selected program files were identical
at 94 bytes. They carry the program alone. The additional 62 leaves
appear in the authored count, which recovery checks separately.
On the 64-leaf case with warm imports and one Lean thread, the generated
project took about 1.5 seconds to check, the reader 7.1 seconds, the
selection and recovery modules 6.1 seconds and the installed client
1.3 seconds. The last number includes Lean startup, checking and executing
both policies. These are single observations with concurrent work.
They do not separate quotation from kernel reduction or measure a
standalone compiler's throughput.

### Why the changed count has a name

An earlier fault probe substituted `(leafOf Letter red)` directly for
both occurrences of `steps` in the definition of `certified` in the
duplicate program. In a fresh generated Lean project on the pinned
toolchain, inspecting the stored value of `AuthorText.user_certified`
showed a reference to `AuthorText.user_certified._proof_1` in place of
the nested proof application. The reader rejected the declaration
before reaching the iteration equation. Giving that leaf a name,
`fewer`, isolates the intended stale-count test. The
[earlier elaboration probe](../reuse/elab.md) records a related case.
Following arbitrary helper names when checking a proof would need a
separate justification.
