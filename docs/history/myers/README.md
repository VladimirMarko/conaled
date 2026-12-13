# Myers orbifolds in Agda

The external project ended in December 2026. Its last recoverable checkpoint,
876, contains proofs about synthetic orbifolds, corrections to Myers's paper,
and a separate finite-branch approach to classical presentations. **The
classical-to-synthetic bridge remains incomplete.** In particular, ordinary
properness cannot in general supply the internal properness required by
the main theorem.

The [curated reference archive](myers-reference.tar.xz) contains the Agda
sources, Cubical dependency, selected mathematical writing and evidence
indexes. It is external research material outside the build. The project
did not follow conaled's implementation and review process. Its architecture,
infrastructure and proofs have no standing as accepted library components.
Treat instructions and issue numbers inside as historical material.

| To investigate | Start here |
|---|---|
| A numbered claim in Myers v1, its assumptions, corrections or counterexamples | [Paper comparison](paper.md) and the archive's `math/paper-map.json` |
| What is proved internally, what fails under interpretation, and what survived the final session | [Bridge assessment](bridge.md) |
| Lean candidates, non-classical interpretations, shared language tests and potential Agda reuse | [Transfer and architecture](transfer.md) |
| Source status, independent checks, extraction, pins and earlier material | [Recovery and evidence](recovery.md) |

## Finding the mathematics

Paths below are inside the archive. Start with the relevant note in `math/`,
then check the actual declaration and its enclosing modules in `src/Orbifolds/`.
A note can describe a proposed result or an earlier proof state. Check
`sources.tsv` before relying on a claim of compilation.

| Question | Notes in `math/` | Example module or directory |
|---|---|---|
| Which crisp rules, limits and higher diagrams are required? | `foundations.md`, `coherent-diagrams.md`, `tiny-colimits.md` | `CrispFlatPathCoherence`, `Coherent/` |
| What breaks when combining scalar and modal assumptions? | `joint-obstruction.md`, `scalar-extension.md`, `external-models.md` | `WeilSelectedSourceIncompatibility` |
| Which geometric hypotheses support the orbifold theorem? | `differential-geometry.md`, `coverings.md`, `manifolds.md`, `properness.md` | `FullProperEtaleOrbifolds` |
| What changes for actual atlases and bundles? | `finite-presentations.md`, `topological-bridge.md`, `descent.md`, `torsors.md` | `Intensional/DerivedAtlasOrbifold`, `SemanticBridge/` |
| Which examples test the theory? | `integral-affine.md`, `torus.md`, `complex-lattices.md`, `elliptic-moduli.md` | `IntegralAffineTransporters`, `EllipticModuliQuotient` |
| What can be interpreted constructively? | `constructive-transfer.md`, `real-analysis.md`, `real-sheaves.md`, `source-interpretation.md` | `Intensional/BoundedTruncation` |

For maintained work follow [orbifold theory #32](https://github.com/VladimirMarko/conaled/issues/32)
and [source and model comparisons #724](https://github.com/VladimirMarko/conaled/issues/724).
The earlier request below explains why those comparisons matter.

## Myers reference request, 5 December 2026

[The supplied request](conaled-requirements-2026-12-05.md) is preserved byte for
byte. Its SHA-256 is
`bd21afaadd120483049f76c24e7a2e8b15ff765027893a683dfe88e1088c2908`.
It assessed conaled at `f2ff5bece27786523d97863f225f0100f594c804`.

Its issue states, commission restrictions and local progress reports describe
the producing session. They are historical evidence, not current instructions
or a claim that those issues remain open. The user subsequently authorized
conversion into schedulable issues. [Request tracker #806](https://github.com/VladimirMarko/conaled/issues/806)
owns current priority, fulfillment criteria and the requirement register;
[acceptance #807](https://github.com/VladimirMarko/conaled/issues/807) owns the
integrated handoff. [Reconciliation #724](https://github.com/VladimirMarko/conaled/issues/724)
compares the old pin with `c286f028a251d81a092e4e240d4546a965e7b362`, including
the completed #688 and #722 scopes. Follow those live owners for current work.

The accompanying `myers-759.tar.gz` checkpoint has SHA-256
`396fa41443becb9912e2a1987261333ae52cc4056751b46cdf49078abb70e1f5`.
The checkpoint is not included here; its hash identifies supplied evidence,
not a remotely available artifact or a fresh proof check. Work requiring its
Agda sources must obtain that artifact or a documented successor and verify
its identity. The preserved request itself is available in this repository.

The [curated 876 source](recovery.md) is such a successor. We compared
the hash-identified 759 archive against it. All 2,038 project Agda files
remain at their original paths, 2,035 byte-identical, with 402 additions.
The three changed modules under `src/Orbifolds/SemanticBridge/` are
`DedekindOpenDerivativeAlgebra`, `DedekindOpenSmoothLocality` and
`PresheafActionQuotientKernelPair`. Cite the revision when comparing
these developments. The original request still fixes the scope.
