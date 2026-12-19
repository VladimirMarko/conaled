# Recover a program by changing models

An author can implement every preserved request on an algebra with
an involution by running it on values with an extra bit. Two toggles
always cancel there. The implementation runs on arbitrary algebras
and agrees with the request wherever the involution law holds. The
same method explains [adjoining a unit](../rules.md). Both use the
ordinary compiler.

## Two different obligations

Fix a carrier with a binary operation, external operations, a seed
and a unary body. A map preserves the seed, the body at every value,
the binary operation and each external operation on pointwise related
arguments. The request accepts only models satisfying the author's
laws. It commutes with every such map between those models.

Choose an admitted extension EX of each raw X and a decoder from EX
to X. Run the request there and decode. This works under two
sufficient hypotheses.

1. For each raw map k from X to Y, provide a preserving map m from
   EX to EY. Decoding after m agrees with applying k after decoding.
   Apply this equality to the answer in EX, then use preservation of
   the request along m under the decoder for Y. This proves the
   unrestricted handler law. It uses no identity or composition law
   on the choice of lifts.
2. When X itself satisfies the laws, a decoder preserving the
   operations and seed lets us apply request preservation again,
   this time from EX to X. This gives agreement. The first proof
   never needed a preserving decoder on every raw X.

The [source lemma](../../../../experiments/expressions/restore/square.forms)
`through` proves the first calculation for two rule predicates at the
fixed zero and one argument profile. The author supplies both models
and the map for this particular square. This avoids quantifying over
a general category of models. In the earlier unit example
`Capability.through_unit` in Extension.lean
applies that same generated lemma to the option map. The cases for
the fresh unit, the old values and the body still need proofs.
The second calculation there is the existing `drop_unit`.

## The involution

Write T for the external unary operation. A plain value stands for x,
a marked one for T x. Lift T by flipping the bit. Lift a map by
applying it to the value while keeping the bit. The seed and point
start plain. For the binary operation and the arbitrary body, first
decode each input, run the original operation, then return a plain
result. Keeping a pending bit across a constant false body would give
true when T is negation.

The [construction](../../../../experiments/expressions/restore/turn.forms)
and [preservation proofs](../../../../experiments/expressions/restore/lift.forms)
are ordinary author source. They include the proof that decoding
commutes with T on lawful inputs. The marked case uses T(T x) = x.
The profile represents argument tuples as functions from finite sets.
A source predicate says that reading the canonical empty tuple or
reconstructing a singleton gives the same operation result. The
extension satisfies it in source. For arbitrary host operations
`canonical` discharges it by function extensionality on zero and one
indices. This is a remaining interface cost.

The [client](../../../../experiments/expressions/restore/client.forms)
asks for b(f(T(T s), T s)). Its preservation proof uses the maps
directly, before specifying any implementation. Recovery produces
exactly the syntax selected by the explicit b(f(s, T s)) recipe.
The explicit route can instead prove agreement by a single use of
involution under f and b. For this single client it is much shorter.
The reusable square takes 19 lines, the flag construction and proofs
take 148 lines, and the request, law and both routes together take
35 lines. These are physical lines with the checked-in formatting.

## How much structure is necessary?

[Swap](../../../../experiments/expressions/restore/Swap.lean) replaces
the bit by a second value. Encode a plain x as (x,T x) and a marked
one by swapping the pair. The operation exchanges components. The
binary operation and body act on first components and encode their
output as a plain pair. This map from flags to pairs preserves every
operation, even if T fails the involution law on the original carrier.
First projection after encoding equals flag decoding. Preservation
along this one map therefore gives *the same unrestricted function*
for every preserved request, and hence the same recovered syntax.

Yet first projection fails the second sufficient hypothesis. With
identity T on Booleans the pair (false,true) projects to false and
its swap projects to true. Identity T is lawful. The extra elements
in the pair model need never be reached from flags. Requiring a
preserving projection on the entire model would exclude this solution.

There are other limits to inference. The
[inversion example](../inverse.md) forgets an operation which has no
uniform expression in the retained monoid operations on all finite
groups. An unrestricted implementation in that vocabulary would
supply such an expression by recovery. Changing presentation cannot
supply every missing operation. Conversely, the
[relative model](../../../../experiments/expressions/restore/TurnClass.lean)
uses just the equation T(T x) = x. The longer expression and the
recovered one have the same class at the free input, despite distinct
syntax. The quotient comparison gives no algorithm choosing the
shorter spelling. Appending a blue letter instead of reversing
separates them on the empty word, producing three letters versus one.

## Execution

[Extension](../../../../experiments/expressions/restore/Extension.lean)
proves agreement on arbitrary scoped terms with any stack tail for
every preserved request at this profile, using the earlier compiler.
[Reverse](../../../../experiments/expressions/restore/Reverse.lean)
instantiates the tag by list reversal. Nested capture produces y,
then reversed y, then x, then reversed x. The stack program uses five
primitive calls. Binding x concatenated with y and concatenating the
bound result with itself instead uses nine. Each copy joins x to y
twice, reverses one copy and joins the two results. Ignoring the
binder and returning the outer x uses zero. Those are target primitive
calls. They omit stack administration, compile time and the internal
cost of list operations.

## Replay

Run `bash experiments/expressions/restore/replay.sh` in the project
shell. It emits ordinary Lean, checks explicit replay and matches
261 entries against the independently read source. Its temporary
directory holds separate logs for the host proofs and compiler checks.
This exercises a particular source and the host reader. The
mathematical proofs quantify over models and requests as stated above.

Three independent assessments of the [proposal](brief.md) preceded
the trial. The [contract assessment](contract.md) separated the two
proofs. The [author assessment](author.md) proposed testing the same
source argument on both theories. The [alternatives assessment](alternatives.md)
suggested the pair presentation. All three completed. Keep recovery
available as a library construction alongside direct installation.
The [combined construction](combined.md) tests how much of that
argument survives when the unit and involution laws must hold together.
