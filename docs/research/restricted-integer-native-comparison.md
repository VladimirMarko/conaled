# The restricted integer line in the native Cartesian universe

[Examples/RestrictedIntegerComparison.lean](../../Examples/RestrictedIntegerComparison.lean)
constructs the native whole-line comparison left open by the
[#702 prerequisite report](restricted-decoder-prerequisites.md). It uses the
actual original translation-by-one Glue line, its restricted family and its
constructed Cartesian admission. It does not replace that line with a constant
one or identify independently chosen fillings.

Let `K` be `admittedInteger`, `q` its classified code path, and `j₀`, `j₁` its
endpoint decoders followed by the original endpoint comparisons with the
independently admitted Cartesian integers. `adjustedPath` has the fixed form

```text
(reverse (ua j₀) ⋆ q) ⋆ ua j₁.
```

The endpoint `ua` paths use native `ofIso` witnesses and the actual target
decoder filling. `wholeComparison` is a native 2-path from this adjusted path
to `ua targetShift targetWitness`. The target is the existing independently
selected translation-by-one equivalence, including its complete witness.

The proof observes transport through a constant presentation. A lawful filler
produces a section of the decoded line; constancy identifies its endpoint
observations. The actual Glue endpoint equations give the classified path's
transport. Native concatenation and reversal comparison paths then identify
the adjusted transport with translation. `uaOfTransportHomotopy` supplies the
whole native path comparison. Equality of forward maps alone is therefore an
intermediate result, not the final deliverable.

`adjusted_complete` identifies the full dependent pair consisting of the path's
forward map and its recovered `HomotopyEquivalence` with the independently
selected pair. The retained `full_witness_comparison` also compares the original
restricted witness, converted and conjugated through the carrier decoder, with
that target witness. Its inverse, fiber-center and contraction observations
remain explicit in the public example. These results use the existing discrete
record recovery theorem under the displayed constant presentation.

Substitution rebuilds the actual construction. `reindexedAdmission` reindexes
`K` along the interval substitution; `reindexed_code`, `reindexed_decoder` and
`reindexed_filling` expose its code, decoder and chosen filling. The endpoint
isomorphisms are whiskered, their native witnesses are rebuilt from the
reindexed target filling, and `rebuiltAdjusted` uses the newly admitted line's
code path with the same parentheses. `adjusted_reindex_actual` identifies this
route with reindexing the original adjusted path. The independently rebuilt
target shift and witness satisfy their corresponding substitution equations.

`rebuiltWholeComparison` transports the whole 2-path to those rebuilt endpoints.
`rebuilt_complete` preserves the complete dependent equivalence record, using
both native map substitution and heterogeneous witness substitution. The
explicit interval specialization is `intervalWholeComparison`, with full
record recovery in `interval_complete`. The interval projection is proved
noninjective at the terminal context, so this is a genuine substitution
control. `adjusted_point` observes every integer moving from `n` to `n+1`;
`terminal_adjusted_nonidentity` rules out identity transport.

The original research probe remains unchanged as provenance. Its smallness,
Unit/Bool non-presentation and diagonal/duplication controls are also retained
in the connected example. The new module is imported by `SquareApplications`.
Focused checking uses the repository's ordinary Lean limits; no added axioms,
admissions or resource increases are needed. An intermediate wrapper around a
reverse-comparison path exceeded the default kernel budget during development.
Using the existing direct `reverseMapRight` theorem and explicit isomorphism
cancellation produced the same required comparison within those limits.

This result remains within the constant-host presentation domain. It does not
complete [#688](https://github.com/VladimirMarko/conaled/issues/688). The lawful
Cartesian filling of the restricted universal decoder remains unconstructed:
the arbitrary diagonal box and duplication-uniformity condition must extend
to all contexts, subcontexts, variable sources and substitutions. An obstruction
to translating the original face classifier does not prove that such a filling
cannot exist. The full beyond-common-host code, decoder, selected-ua, witness
and structure-path comparison remains a separate obligation under #688.
