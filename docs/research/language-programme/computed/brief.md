# Which substitutions can an author trust to preserve rejection?

Assess [#1003](https://github.com/VladimirMarko/conaled/issues/1003)
at 185462c76217b62127f47de6e7e8fc62d3d6ce92. The issue text was saved
with the brief. Ignore pending changes for the separate guard study.
See [name substitutions](../merging.md)
and Examples/NativeBit{Frames,Keys,Items,Queries,Actions,Merges,MergeCases}.lean,
NativeBitLimits and DependentPairTheoryTransport. Coordinate with #288.
Vladimir wants independently checkable, reusable mathematics with
minimal commitment to special language primitives. A useful author
interface should expose the evidence the author must supply.

Candidate to challenge. Keep the checked telescope constructors as
a fragment. Let an author supply checked images for variables. Act on
the unreduced expressions by actual substitution, separately computing
normal words and payload origins. Use a finite test on images to decide
whether every answer in that fragment survives. This might avoid the
need for all binary environments to restrict. Do not assume all inhabitants
of a record are generated, all names are roots or arbitrary old terms
are decidable. The precise representation and test are open.

* Reflection. Which finite conditions are necessary and sufficient?
  Probe overlapping word families, and collisions with declarations
  at fibers absent or present before substitution. Give a decisive test.
* Typing. How can existing laws generate typed substitutions and
  transport normalization under binders while preserving the exact
  requests? Identify the first missing evidence and a small repair.
* Author. Challenge the cost and generality of the proposed interface.
  Compare alternative designs for building and composing checked
  requests. Which tasks should be automatic? Give an observable client
  that distinguishes the choices.

Work independently with the pinned files and applicable guides. Inspect
code. Small private experiments with existing dependencies are allowed.
No shared builds, checkout or tracker changes or reading other reviews.
Save a concise report suitable for publication. Include the case for
retention, risks with evidence, a concrete alternative or correction,
discriminating tests, prior exposure and limits. Distinguish proved,
observed and conjectured results. Cite primary sources for external claims.
