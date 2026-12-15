# Authoring mutually delayed streams

Both [pair updates](codata.md) can be given as recursive equations.
The author chooses the two expressions, where to delay and which earlier
solution to read. One library proof turns their trajectory equations into
solutions. In this fragment a new simultaneous recursion primitive would
duplicate that work.

## Run

From the project shell at the repository root run

```sh
bash experiments/expressions/guarded/replay.sh
```

This emits and replays both projects, checks the ordinary comparator,
compiles the comparison proofs and requires rejection of two altered
projects. See the printed directory for sources and logs. These are
definition and proof checks. #1155 concerns executable producers for
finite requests.

## What the equations mean

Let u and v start at the two components of x. At n+1 take
u from l applied to v at n and v from r applied to u at n.
Both dependencies point to the previous tick. Updating in place and
letting r see the new u changes the equations.

[Feedback](../../../../experiments/expressions/guarded/Feedback.lean)
uses [Body](../../../../SquareKit/GuardedStreamCompiler.lean) with one
recursive stream of pairs. The syntax tree is finite. Its labels may
contain total functions and previously supplied streams, so finite
syntax gives no serialization or cost guarantee. The interpretation
maps a unary function pointwise and derives causality by congruence.
The author supplies the delay outside both updates. The compiler
proves semantic guardedness and the solution law. In the reverse
direction `projected` packs any streams satisfying the independent
initial and successor equations into a fixed point. Thus
`cross_unique` gives existence and uniqueness among *pairs* of streams,
even with different small types for the two components. Agreement
holds for any solver filler. The initial value in the delay remains
part of the meaning.

[Cross](../../../../experiments/expressions/guarded/Cross.forms)
chooses identity and successor. [Rapid](../../../../experiments/expressions/guarded/Rapid.forms)
chooses successor and twice the input plus one. Each supplies an
actual body, certifies its guard and imports the corresponding clock
equation from the earlier coalgebra project. The `from_step` adapter
uses the second projection of that equation. This works because the
earlier readout was the state itself. It would require additional
reasoning to reconstruct a hidden update from a quotient readout.

A later definition adds both components pointwise, then references
that scalar stream in a second guarded body. The new equation emits
zero initially and adds the previous tick's total to its previous sum.
This explicit adapter changes coefficient type between bodies. The
reference is to an already solved definition, with no new recursive
edge back to the first body.

[Compare](../../../../experiments/expressions/guarded/Compare.lean)
identifies both solutions with their independent formulas and the
coalgebra unfoldings at every coordinate. It checks uniqueness on the
changed equations and both running sums against list sums over those
formulas. Keeping the old reference for the changed program yields
one instead of two at tick two.

## What rejection tells us

* An immediate swap fails the guard and has distinct solutions, the
  two constant diagonals at zero and one. Uniqueness would contradict
  this, so the operation fails semantic guardedness too.
* Applying a constant operation to the current recursive variable fails
  the same syntactic check. Its meaning ignores the variable and is
  guarded. A more precise admission policy could accept it.
* Removing the delay from Rapid breaks the proof by reflexivity that
  the guard holds. Restoring the delay but substituting the old update
  breaks the application of the trajectory proof to the new body.
  [Replay](../../../../experiments/expressions/guarded/replay.sh)
  tests these separately in the emitted modules.

## Who supplies what?

The same implementer used the independent change from #1153 on both
routes. This measures reuse after exposure. The implementer had access to
repository documentation, the design assessments, the counter solutions,
the project frontend and Lean 4.35.0 diagnostics. There was no separate
resource budget. Author model version and configuration were unrecorded.
The change was known when designing the guarded interface. Only the
[coalgebra trial](codata.md) tested a change after freezing its support.

Each project version has
seven definitions and four proofs. The import bindings grew from 30
to 32, contributing most of the 43 and 45 lines. The
[ordinary pair](../../../../experiments/expressions/guarded/Plain.lean)
takes 40 lines for both implementations with three shared imports,
seven definitions and four proofs per version. Both
versions expose the same two updates, initial value, delay, projection
to totals and summation. Both rely on the same 121 lines of library
and controls and the 71 lines of separate comparison proofs, in
addition to the underlying counter projects. Use `wc -lc` on these
sources to check counts.

The individual project proofs apply existing theorems. The new
arithmetic was already required for the coalgebra. The separate
comparison uses ordinary Lean for the simultaneous projection laws
and the independent specification. During library development the
append proof left a mapped singleton under a sum. Commuting the
addition and using definitional equality closed it. Both emitted
project proofs checked on the first attempt. This trial provides no
evidence for general dependency scheduling, arbitrary simultaneous
systems or least solutions. Those remain with #763.
