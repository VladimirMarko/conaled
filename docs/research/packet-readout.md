# Recovering a missing readout

[#1478](https://github.com/VladimirMarko/conaled/issues/1478) asks how much
of the last step an author has to write. In the [compiled parser](packet-compilation.md)
the author provided a function from stored answers to requested answers.
It discarded the annotation for a branch client and did nothing for an
exact client. That choice alone made the existing branch image fail a new
exact request. Can we derive a different function while keeping all the
transitions?

The independent question in [inversion](inverse-specialization.md) is
similar. Given only the input value and the multiplication operation,
choose an answer y satisfying y x = 1. Here the specification itself
does not have to compute the answer.

## One finite search

[FiniteReadout](../../Applications/Languages/FiniteReadout.lean) takes
inputs, a retained key per input, a decidable relation between inputs and
acceptable answers, candidate answers and a fallback. For each distinct
key, try answers in order. Each must satisfy the relation at **every**
input having that key. A lookup miss or exhausted search uses the fallback.
The result is always a proposal. Check the resulting function on every
input with `Fits`, including when importing a table written elsewhere.
The first entry for a key wins. The checker does not demand unique
keys or a particular list order.

* `complete` proves success if a valid function exists whose answers on
  all live keys are offered. With a partial list, failed checking can
  still leave the question open.
* `obstruction` excludes every function of a key when two inputs sharing
  that key have incompatible answers. Pairwise checks alone would miss an
  empty intersection of three sets with nonempty pairwise intersections.
* Callers must justify coverage of the inputs and connection to execution.
  The shared theorem supplies neither a grammar semantics nor group laws.

## Change the caller, then change the policy

[PacketReadout](../../Examples/PacketReadout.lean) uses the reachable
residual pool, the existing branch observation and equality with the
requested exact first witness. Offer all distinct exact outputs. Every
valid function must choose one of them on each live key. Thus `possible`
decides existence for this representation. The residual coverage theorem
extends the finite check to all words.

For the preferred true annotation, the branch result (false,false) must
become (false,true). Absence remains absence. This one entry change is
enough to satisfy the caller that [the old checker](../../Examples/PacketReplay.lean)
rejected on this branch image. The literal two-entry readout checks even
when reversed. Dropping the success entry fails. Mapping it once across
the four output slots yields exactly the previously installed exact
image. Both have four rows. The benefit is reusing the transition
code. `replay` uses the original transition proof and the new observation
proof, retaining the branch numbering and the closed bit over every command
history. `checked_run` instantiates the independent packet oracle.

Editing the policy to false rejects the old mapping. Recalculating now
gives the unchanged branch image. Changing the grammar to the fork makes
even an arbitrary such mapping impossible. The words 0 and 1 have the
same successful branch and different exact annotations. Keep the richer
image in that case. This obstruction concerns functions of the branch
answer. It does not rule out recomputation from an input history.

## Change the group operation

[InverseLookup](../../Examples/InverseLookup.lean) offers all enumerated
values, keyed by the input itself. The caller proves that the list
contains every group element. This ensures that every inverse is among
the offers and every input is checked. With that proof the group laws
give completeness. The search uses multiplication and equality.
Right cancellation identifies the accepted answer at each input as its
inverse. Without coverage even an empty list would pass the row checks.
One can also run the ordinary inverse as the
implementation of the added unary primitive. Both implementations use
the same interpretation of every existing operation, including inside
bindings. The checked command takes any scoped term and saved tail.

XOR on four values gives the identity table. With cyclic addition on the
same values, 1 and 3 exchange places. The old table fails. The actual
compiled variable example takes 1 to 3. Keeping only the square cannot
work on this second group, because 1 and 3 have equal squares and need
different inverses. This test uses the transported group product. The
ordinary multiplication of natural residues would be a different key.

The extra dispatch changes the available operations. Without it,
[the power criterion](../../Examples/MissingInverse.lean) still applies.
Uniqueness and preservation under homomorphisms determine the mathematical
answer without supplying a common exponent across all finite groups.
A table proves a fact about one operation, while a supplied exponent can
support one term for an entire class. An isomorphism transports that law.
A table with externally numbered entries must also transport its keys and
values, or be checked again.

## What is paid for

The two clients each supply a key and one local relation. The parser
also needs its finite residual theorem, exact observation and valid
compiled image. The algebra client supplies an enumeration with coverage,
the group laws and decidable equality. This count excludes the existing
compiler, the correctness proofs for the primitives, and any external
encoding. The following counts use one candidate test for one key and
answer, and one check per original row. A test scans at most the row
count. It can stop at the first disagreement. Key comparisons,
deduplication and internal operations are separate from these counts.

| Input | Rows | Keys | Offered | Candidate tests | Independent checks at most | Table entries |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Packet, either policy | 13 | 2 | 2 | 3 | 13 | 2 |
| Fork | 5 | 2 | 3 | 6 | 5 | 2 rejected |
| Either group | 4 | 4 | 4 | 10 | 4 | 4 |

Packet search tries success first and absence second. Fork search exhausts
all three choices on the conflicting key and reaches absence last on the
other. For each group every output occurs exactly once, so the four
searches visit 1 + 2 + 3 + 4 candidates in total. The independent checks
in this table cover the readout only. Replay still checks the parser's
initial state, output entries and two transitions per live row separately.

For the packet, installation adds four lookups of at most two entries
each. It adds no instructions, transitions or output slots per request.
With an unchanged caller the direct route avoids this search entirely.
For the scoped argument in #1090 the extra primitive costs one dispatch
after the argument, giving 29 instructions and three primitive calls per
invocation. A table dispatch scans at most four entries in this trial.
The ordinary inverse needs no table. The exponent-two shortcut on XOR
costs only the original 28 instructions. Cubing handles both groups in
63 instructions without adding a primitive. These are counts of code
and work, with no claim about relative time inside an operation.

## Adoption and remaining choices

Keep finite readout recovery optional when a library wants to reuse a
fixed producer. Keep the specialized power and direct compilation paths.
The extra table has little value for an author who already has a direct
inverse. Its advantage is the independent check of an imported mapping.
The common method actually improves parser reuse for an exact caller.

The [combined extension](language-programme/restore/combined.md) obtains
a term by running a preserved request in another model. Both extension
orders fail without a change to multiplication. Its two successful
recipes cost less to write directly, and neither literal tree equality
nor agreement on lawful inputs proves the other approach always works.
[Equation search](language-programme/enumerate.md) instead starts from a
specified judgment and effective rules. The finite readout test does
not enumerate derivations. [Uniform recognition](language-programme/recognition.md)
explains why one finite failure cannot rule out every uniform program.
As in [selected proof replay](language-programme/recipe-replay.md), check
exact syntax only when a downstream use depends on that choice.

The next manual decision is identifying which retained data a caller
can trust after a change. Carry the checks back to the source assignments
and test which explanations survive a changed implementation in #1479.

Replay in the development shell with
`lake build Examples.PacketReadout Examples.InverseLookup`. The two
`checked_run` proofs consume literal tables. Neither calls the proposer.

For an independent control, change just the proposed answer in the first
check below. Missing the preferred annotation invalidates the proof.
The second check asks for an equation at all four inputs without supplying
an inverse in the test.

```sh
lake env lean --stdin <<'LEAN'
import Examples.PacketReadout
import Examples.InverseLookup
open FiniteReadout PacketParser.Quotient PacketReadout
example : Fits (FiniteGrammar.pool (packet true)) branchKey Wanted
    (read [(some (false,false),some (false,true))] none) := by decide
example : letI := InverseSpecialization.cycleGroup
          InverseLookup.Accepts (Fin 4) InverseLookup.inputs
            [(0,0),(1,3),(2,2),(3,1)] := by decide
#check PacketReadout.checked_run
#check InverseLookup.checked_run
LEAN
```
