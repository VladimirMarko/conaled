# When can two equations be solved one at a time?

For [#763](https://github.com/VladimirMarko/conaled/issues/763), solve the
second equation at each proposed first answer. Substitute that family of
answers into the first equation, solve it, then evaluate the family there.
The [two decomposition proofs](../../SquareKit/Simultaneous.lean) justify
this Bekić construction by different arguments.

## Selecting the answer

[Guarded streams](../../SquareKit/GuardedStreams.lean) give a unique solution
when each tick depends only on earlier inputs. A joint guard on the two
registers suffices. Holding the first stream fixed guards the second
equation. Strong induction on time proves that this inner answer itself
depends only on earlier values of the parameter stream. Thus substitution
leaves a guarded first equation. The reconstructed pair solves the original
system, so uniqueness identifies it even if the two calculations fill
unavailable coordinates differently. This test can miss systems where
one direction of dependence is instantaneous.

[Least solutions](../../SquareKit/SelectedFixedPoint.lean) require continuous
components on a product of pointed ω-CPOs. For fixed x, let s(x) be the
least solution of y = g(x,y). A larger parameter gives a pre-fixed point
at the smaller parameter, hence s is monotone. Given a chain of parameters,
pair it with the chain of answers. Continuity of g makes the supremum of
answers pre-fixed at the supremum parameter. Leastness gives one inequality
and monotonicity the other. This proves continuity of s without assuming a
parameterized solver. Only the second order needs bottom until the outer
iteration. For any simultaneous pre-fixed pair (x,y), s(x) ≤ y, so x is
pre-fixed for the reduced equation. This proves minimality of the
reconstructed pair. The proof uses Mathlib's product chain supremum and
continuous maps, and the existing iteration bounds.

In either case a local square on the original body transports the nested
answer. Guarded transport uses a coefficient map. Least transport uses a
strict continuous map on the joint state, so bottom and the chain of
approximants survive. Parameter substitutions compose by function
composition. These results compare answers. They give no equality of
iteration counts.

## Checked clients and limits

[The clock and certificate clients](../../Examples/Simultaneous.lean)
exercise both routes.

* From (0,0), read (x,y) and install (y,x+1). The first five readings are
  (0,0), (0,1), (1,1), (1,2), (2,2). For arbitrary advance and initial
  diagonal, every n observations from tick i cost n producer steps and
  leave tick i+n. The [delivery judgment](../../Applications/Progress/Streams.lean)
  counts abstract steps. Taking parity sends successor to negation and
  preserves these traces and residuals. Removing the delay requires an
  impossible instantaneous Boolean pair. The output of any admitted
  [feedback witness](../../SquareKit/SelectedFeedback.lean) returning the
  state agrees with the nested answer. No general trace law follows.
* Split the [partial countdown](../../Examples/IndexedPartialComputation.lean)
  into a worker reading the relay and a relay copying the worker. Eliminating
  the relay recovers the original transformer. Both registers return the
  specified trace and dependent value when enabled and bottom otherwise.
  Reindexing the family transports both registers. Two successive parameter
  changes retain the certificate under their composite. Replacing the
  worker by identity admits every successful diagonal, while the selected
  diagonal is bottom.

The [earlier inventory](paradox-capability-reassessment.md) identifies
selection, guarded compilation and internal certificates separately.
The [guarded compiler](../../SquareKit/GuardedStreamCompiler.lean) checks
syntax and its interpretation. Decomposition here consumes a semantic
guard and supplies no syntax for the inner solver. Likewise the
[internal certificate solver](../../Examples/InternalCertificateSolver.lean)
has its own admissibility evidence. Its availability does not establish
continuity of arbitrary tracked transformers. That remains the question
of [#771](https://github.com/VladimirMarko/conaled/issues/771). No such
bridge is needed for the continuous countdown. The finite lag estimates
in [bounded histories](language-programme/projects/windows.md) are extra
implementation evidence beyond these solution equations.
