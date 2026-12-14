# Which packet extensions need new obligations?

The author wants to invent operations, interpretations and preservation
contracts with a small general core. The experiment asks whether an old
interpreter author has to do any work after adding a source distinction.
Read [#933](https://github.com/VladimirMarko/conaled/issues/933). Use
d4f0f204ed0df8e700fcf390f6c579dc3580e4ff throughout. The relevant files
are Examples/FinalPacket*.lean, OpenPacket.lean, PacketInteraction.lean,
PacketVariant.lean, PacketBinder.lean under Examples and the reports
final-packets.md and exchange.md in docs/research/language-programme.

## Proposed experiment

A reviewer needs to distinguish an explicitly requested extra selection
from an automatic extra selection even in nested packet bindings.
Only the terminal selection has this distinction. Keep the entire prior
API and target, journal, execution, substitution and capture examples.
Consider extending Algebra with a fourth field, or requesting it only
from interpreters of terms using it. A candidate implementation stores
the old Code and one Boolean restricted to programs ending at extra when
set. For such a program an interpreter can run the old code with its
extra field replaced. Compare the local Program presentation as well.
Existing quotation reflects old Code. Test what can still be recovered
from it, what requires more information and which laws need proof.
The candidate is a hypothesis. No commitment to a tag, lowering change,
new core operation or adoption. No general-purpose syntax is required.

## Independent questions

* Contract. What obligations follow from the old interface and what
  needs proof? Consider preservation, substitution and recovery.
* Client. Who must change, which misuse can still pass, and how would
  an author test this on nested programs?
* Alternative. Can a different presentation better isolate the new
  requirement? Identify assumptions about the shape of the syntax.

Use read-only inspection and paper arguments. Save each report in the
assigned private path, named contract.md, client.md or alternative.md.
No checkout edits, shared validation, external messages or issue actions.
Report evidence, first missing obligation, discriminating tests, limits
and any relevant cross-exposure. Do not read the other reports.
