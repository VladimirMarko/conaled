# Finding lifts by transposing squares

[The experiment](../../experiments/lifting-search/plan.py) for [#853](https://github.com/VladimirMarko/conaled/issues/853)
searches for a proof of existence of a diagonal satisfying both triangles.
Run `python3 -B plan.py` and `python3 -B holdout.py` in that directory.
Both print the goals they visit. The two Lean files replay the suggestions
without Python or search.

## What an author supplies

Write each boundary arrow as a base name preceded by the functors acting
on it, outermost first. Give the left and right functor names of each
adjunction and the Lean term for the adjunction. Register a terminal
lemma by its boundary, proof head, required facts and observation.
These names are local abbreviations supplied by the author. The script
does no elaboration, unification or validation of a fact name.

For a square from L i to p, move to i and R p. In reverse move the
outer R back to the left. Calling `adj.moves(goal)` exposes a single
step. In Lean use `s.right_adjoint adj` and bring back the diagonal by
`(s.rightAdjointLiftStructEquiv adj).symm`. Mathlib derives the two
triangle equations by naturality of the hom equivalence. It supplies the
dual operation as well. The equivalence retains the actual diagonal
before the final map on Nonempty forgets which lift was used.

Missing hypotheses and weaker observations eliminate branches. Among
complete proofs of exactly the requested strength, prefer fewer moves,
then lower declared cost. Cost is an author estimate with unit defaults.
The search stops at depth three by default and skips repeated boundaries
on each path. This assumes rules depend only on that boundary and fixed
facts. It cannot identify equal functors with different names or discover
a missing naturality theorem. A reverse move with no required counit is
rejected in the test, as is an endpoint lemma offered for a diagonal.
An endpoint comparison also cannot recover a whole filler, as the
[distinct sections](../../experiments/interpretations/Replay.lean) show.

## Results and limits

[Mixed](../../experiments/lifting-search/Mixed.lean) starts with the crisp
tree square. Constant objects on the left suggest evaluation at the point
on the right. Lawful composition supplies the premise of point lifting.
The hom equivalence commutes with precomposition. To test the actual
computation, `Crisp.Trial.chosen` selects one reconstructed inducer on
the generic family and branch. Its two triangle proofs give the branch
equation and its typing over the family. `computation` chooses a vertical
line witness before quantifying over substitutions. Both the branch
equation and the whole constant line survive every change of arguments.
There is no assertion about choices made again after substitution.

The [direct proof](../../SquareKit/Internal/Cubical/SmoothCrispLift.lean)
already solves that case in a few lines. Reassociation and counit
naturality discharge the triangles once the author has provided the
witness. Rewriting the boundary equations alone leaves the existential.
Packaging the point lemma and spelling out the square cost more here.

After freezing the script at SHA-256
`a38a69f3fbd78f6e6b21d4dd2548bbde23ecddc2d1e03188d9b960c7012147c8`,
I supplied a [new problem](../../experiments/lifting-search/holdout.py).
An inclusion of generators gives a map of abelianized free groups.
Can a compatible partial assignment lift through a surjective map of
commutative groups? The script put the two available adjunctions in
the required order, first abelianization, then free group. In sets, keep
the assignment on the image and choose a preimage elsewhere.
[HeldOut](../../experiments/lifting-search/HeldOut.lean) proves that
set lemma and checks the emitted expression unchanged. The author wrote
the terminal proof and supplied both adjunctions. The new contribution
from search was the sequence and its reconstruction term. This was a
single self-administered test with one applicable outer functor at each
stage. It gives little evidence about ranking competing solutions.

One sequential Lean profiler sample per file with one worker and zero
threshold gave the following times in milliseconds. The direct baseline
uses the existing proof with the declaration renamed. The other files
include their adapters and controls. Only the second row includes the
vertical line test. These are separate profiler
categories, sensitive to imports and noise.

| File | Elaboration | Type checking |
|---|---:|---:|
| Direct mixed proof | 23.6 | 12.8 |
| Mixed replay, inducer and computation test | 111 | 53.7 |
| Generator extension and replay | 11.7 | 3.25 |

Keep the existing direct proof. Use the Mathlib equivalence manually
when a diagonal must be transported. The bounded search can suggest a
composition given an inventory. The test establishes neither automatic
inventory construction nor a general checking or author-time saving.
