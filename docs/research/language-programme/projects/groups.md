# Which bindings should an author have to repeat?

Give authors a library operation when the mathematics repeats. For a
repeated list of names, keep explicit imports available and try sharing
an ordered selection at source preparation time. The first result here
supports a **specialized prefix operation**. The second gives a small
case for alias lists but offers little reason to change the core or
require a language feature.

## Repeating an existing choice

[Cross](../../../../experiments/expressions/guarded/Cross.forms)
and [Rapid](../../../../experiments/expressions/guarded/Rapid.forms)
share 26 of their 30 and 32 bindings respectively. Both use the same
guarded constructors, natural arithmetic and proof interfaces.
Another ten occurrences select different starting data or arithmetic.
The unrelated [tape client](../../../../experiments/expressions/draw/TapeExample.forms)
uses `yes` for Option.some. Both counters use it for Bool.true.

[Selection](../../../../experiments/expressions/groups/groups.py)
takes a catalogue of ordinary single-line library bindings. A line
beginning with @ in a separate preparation file requests exactly the
given names in order. No wildcard, overload choice, renaming or
implicit law. Use a regular binding for a different alias. This
prototype accepts trusted inventories and line-oriented selectors.
Final name and expression checks belong to ordinary project admission.
The emitted forms file and a row per line (compact line, inventory name,
inventory line) make every path inspectable. Literal lines use an empty
inventory name and row zero. The full inventory must be well formed
even if a selection is small. Provider checking concerns selected
members. Adding a valid unused alias `s` leaves the old expansion
unchanged, avoiding a collision with a local parameter.

[Regeneration](../../../../experiments/expressions/groups/compare.py)
checks byte equality against all three original clients, with the
original bodies included. The 1,330-byte counter inventory replaces
the same block twice with two 152-byte requests. The 4,365 bytes of
caller source drop to 2,009. Including the inventory saves 1,026
bytes, less than the 1,643 bytes of the prototype expander. Copying
the original block requires no additional software. The 1,156-byte
tape inventory has just one client and its 176-byte selection is pure
overhead in the combined source count.

[Simple forwarding](../../../../experiments/expressions/groups/Forward.lean)
adds 355 bytes, saving only eight in the two callers. Its two names
wrap the lift and the accumulation theorem. A Lean export alone works
with a qualified name in ordinary Lean but failed with the absolute
name generated here. [Replay that distinction](../../../../experiments/expressions/groups/export.sh)
before relying on aliases. [Specialization](../../../../experiments/expressions/groups/Totals.lean)
puts the zero-seeded sum and its law behind two names. With its 336
provider bytes the total is 4,109. It removes the guarded sum body
and its guard proof from each caller, also removing those local
declarations from the caller interface. Only clients of the preserved
operations and laws transfer. This choice fixes both Nat addition and
the seed.

## A change after freezing the providers

An independent setter asked for backlog B and exposure E, both starting
at zero. At each step add the first component x to B and the **old**
B to E. Prove that E(n) sums the first n exclusive prefix sums of x
and check against the old oracles. Keep a thin consumer and import
the law separately.

Three separate agent contexts each got one route, the task, working
examples, prebuilt support and the hint that congrArg and Eq.trans
were available. They had exposure to earlier coordination and were
told where to find their assigned interface. None saw another trial's
solution. All reported success at first emission and first public
replay without further help. These are informed trials with different
authors and choices of factoring. They do not quantify human effort,
learning, elapsed time or a causal advantage of one interface.

The requested configuration was GPT-6.3 Astra with high reasoning.
The repository pins Lean 4.35.0 for replay. The actual model build,
runtime configuration, individual compiler version logs, context
usage and per-author resource limits are unavailable. The comparison
uses the first submitted solutions. For replay the shared check's
theorem and axiom query use shared_steps in place of sharedSteps,
adding two bytes to the original check count.

| New caller source | Bytes | Binding bytes | Binding occurrences | Distinct choices |
| --- | ---: | ---: | ---: | ---: |
| Explicit | 2469 | 1616 | 36 | 29 |
| Grouped | 1274 | 428 | 36 | 29 |
| Shared sums | 1231 | 634 | 17 | 15 |

Count UTF-8 including line endings, excluding untouched files and
separate oracle checks (1289, 1655 and 1684 bytes respectively).
Charge the above provider and expansion setup once where used.
The explicit author copied 26 library lines from Cross. The grouped
author's **own** expanded source costs 2,421 bytes. Its 1,147-byte
difference measures spelling alone. Both constructed running and
proved its guard in a new project. The specialized client reused those
decisions and proved the two uses with the same provider law. The
thin module binds only running from Totals. It still imports the
whole Lean module. An attempt to use its law without selecting it
fails even though it is available transitively.

[Agreement](../../../../experiments/expressions/groups/Same.lean)
is definitional for arbitrary input streams and all four installed
outputs. Each proof client independently connects to the mathematical
oracles. At tick four the exposures are 1 and 4. Adding the new
backlog instead gives 3 and 11. The first input has first components
0,0,1,1. The second has 0,1,2,4.

## Admission and rebuild work

The original public proof-root replays built seven generated modules
each for explicit and grouped selection, six for shared sums. The
first two also separately replayed six-module thin roots. All start
with installed dependencies. The shared route additionally needs the
prebuilt Totals module. Rebuilding that provider costs one Lean
module on top of the common support before checking its consumers.

The joint replay builds Forward, Totals and the edge inspector once.
It shares identical generated files across the three proof roots,
building twelve distinct modules plus five Lean checks. Across all
thirteen emitted bundles, including both tape routes and the mutation
controls, it reconstructs the translations byte for byte and checks
the claims in eleven separate provider environments. A provider
can re-export a declaration. Importing every provider together would
let an unrelated import satisfy a claim. These counts describe the
scripts' actual work. The following observations about invalidation
give no minimal rebuild bound.

## What to recheck

* Changing a catalogue row from Interface to Steps preserves the
  compact text and line map. It changes the expansion and makes the
  old generated bundle stale. The new route checks. Both name the
  same declaration, SingleDraw.start, defined in Steps.
* Duplicate `yes` selections fail on line two in either order.
  A missing inventory law points at compact line five, whereas
  removing its selection fails in the expanded file at line 41.
  A provider check correctly rejects Feedback.lift attributed to
  Init even when the rest of the client imports Feedback.
* [Immediate dependencies](../../../../experiments/expressions/groups/Edges.lean)
  include proof bodies. Both installed sum laws use Feedback.accumulated,
  Forward.accumulated or Totals.law according to the route.
  Equality of proofs alone cannot establish that. Altering Forward.lift
  to read one tick ahead preserves the selected name, type and generated
  clients byte for byte. The authored proofs still pass for their new
  totals. The independent [comparison](../../../../experiments/expressions/guarded/Compare.lean)
  fails. Regenerating identical source cannot validate a changed provider.
  This experiment rechecks the affected clients. It supplies no minimal
  invalidation algorithm or transitive execution certificate.

Run the [guarded](guarded.md) and [draw](draw.md) replays, then
`bash experiments/expressions/groups/replay.sh GUARDED DRAW` with
their evidence directories. It emits and compiles clients in separate
directories. The original author trials used the public replay command
as well. The grouped expansion check is an additional step before that
boundary. The separate [ordinary implementation](../../../../experiments/expressions/guarded/Plain.lean)
has no dependency on selection.
