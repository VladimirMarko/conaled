# Remembering which selection the author requested

The packet reviewer asks whether an author explicitly requested the
extra selection. An automatic choice can give the **same dependent
packet, same exact scoped code and same journal**. This extends the
[late interpretation experiment](final-packets.md). That experiment
recovered every uniform observation from the quotation of the old
three operations. Its proof still holds for those operations.

## Replay

In the project shell run

```sh
lake build Examples.PacketRequested Examples.PacketOriginControls
lake env lean -EhasSorry --stdin <<'LEAN'
import Examples.PacketRequested
import Examples.PacketOriginControls
open SquareKit.FinalPacket SquareKit.FinalPacket.Origin
#eval observe (staged (nested .request Late.free))
#eval observe (staged (nested implicitChoice Late.free))
#check preserves_iff
#check runOnly_eq
#check payload_injective
#check no_decoder
LEAN
```

In both runs the two bindings hold 8 and 16 and the selection returns
fields 8 and 9. The explicit choice is marked true and the automatic
choice false. [The controls](../../../Examples/PacketOriginControls.lean)
also read the outer binding, the inner binding and the host selection.
Reversing the two substitutions changes the free-variable result to
9 and 10 and the bindings to 9 and 18. The mark survives.

## What a new author must supply

Every [old tree](../../../Examples/PacketInteraction.lean) ends in
exactly one selection. Each binder has just one packet body. An index
term cannot insert another packet operation. The correspondence between
uniform code and trees lets us use these facts for [the extension](../../../Examples/PacketOrigin.lean).

Represent a new source by the old code and a bit. A true bit requires
that the code end in the extra selection. The source induction principle
shows that old programs, requested leaves and binders suffice. Binding
copies the mark. Substituting any typed index expressions preserves
eligibility, lifts under each binder and composes. The new operation
can therefore reuse the old fold with its extra clause replaced.

| Caller | Needed operations | Comparison obligation |
| --- | --- | --- |
| Old program | Existing algebra | Existing homomorphism |
| All programs | Extend the algebra by a requested selection | Old map plus one equation for the new selection |
| Known old branch | `localRun` takes an impossible premise for any extra requirement | Same as the old program |
| Known requested branch | [Only binding and the requested selection](../../../Examples/PacketRequested.lean) | Two equations, one per operation |

Any old algebra can copy its extra clause. Any old homomorphism then
reuses its extra proof. This lift preserves all old observations and
forgets the distinction. For independent choices, `preserves_iff`
obtains necessity by testing a leaf and sufficiency by reusing old
uniformity. The identity on identical old Boolean algebras can fail
the added equation. In the last row of the table, fill both original
selectors with the new handler. The `no_host` proof by tree induction
establishes that even changing the host selector has no effect there.

## What reaches the reviewer

[Recording](../../../Examples/PacketRecord.lean) pairs any old observer
with a Boolean. Both projections are checked by comparison maps. Applied
to quotation, this gives a target and one static bit. Execution of the
ordinary target still produces the two fields with any stack tail intact.
The bit travels separately. Its equality to the source reviewer result
is part of the guarantee. Substitution changes the term in the record and
preserves the bit. It also acts on the recorded journal by environment
pullback.

No function of the target alone can recover the mark, even after a fixed
substitution. The local [program certificate](../../../Examples/OpenPacket.lean)
also collapses the two forms. Equality of those certificates is exactly
equality after erasing the mark on this image. Pairing the target with
the bit determines the restricted source, by the old reflection theorem.
This is uniqueness on the image. It gives neither a decoder for arbitrary
targets nor independent authentication of a supplied bit. Flipping the
bit of a requested leaf produces the record of a different valid source.
A check of eligibility alone accepts the change. The theorem
`reports_iff` characterizes faithful reporting by three checks on old
code, requests and propagation through binding.

Four controls separate the laws.

* A reviewer that resets the mark on binding passes a direct request
  test and commutes with substitution. It loses a nested request.
* A requested handler that inlines only nonvariables preserves the
  dependent result but breaks substitution on cached targets. The
  generic delayed interpreter remains valid. Reusing an old result
  after substitution is an additional property.
* A retained and an inlined binding have equal results and equal marks
  but different syntax. The binder here supplies the eventual selection.
* In `unused_binder` the [LF exchange](exchange.md) loses an unused
  inner binder after swapping the free variables. With either mark,
  both forms retain that mark and return the same compiled fields
  `(y+2,y+3)` for all inputs. Their emitted terms differ. The LF
  conversion test concerns only the original unmarked fragment.

## Assessment and limits

The [brief](origin-trial/brief.md) disclosed the candidate bit to all
three independent assessors. Their initial reports were paper arguments.
The [contract assessment](origin-trial/contract.md) isolated the missing
equation and the bit-flip test. The [client assessment](origin-trial/client.md)
identified the lost mark under a binder. The [alternative](origin-trial/alternative.md)
showed how to drop both earlier selectors for a known request. The
checked constructions above exercise each suggestion.

Changing the existing record in place would reach eight full algebra
definitions, one record update and ten map definitions in the four
frozen FinalPacket modules. Those are source counts, not a measured
migration. The separate extension changes zero of them. An author
who wants the new distinction has to carry it through both binds in
the new nested helper. Calling the old helper after erasure loses it.
For this reviewer keep the old language available and record the
distinction only where it is needed. A packet operation combining two
independently selectable bodies would invalidate the single-leaf argument.
This trial gives no reason to put a tag on every compiled value.
