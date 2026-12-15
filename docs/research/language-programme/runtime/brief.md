# What can we claim about an installed executable?

Decision for [#1056](https://github.com/VladimirMarko/conaled/issues/1056)
in [the language programme](https://github.com/VladimirMarko/conaled/issues/900).
The aim is a meaningful execution claim for a scoped author program.
Keep language semantics independent of compiler hints, allow independent
ordinary use and make any residual trust inspectable. No particular syntax,
new language primitive, backend, general build reuse or production service
is required.

Use [faf11c5b](https://github.com/VladimirMarko/conaled/tree/faf11c5bcb10437de7a06deb5d08c5e962098634).
Inspect experiments/expressions/{scope,frontier,materialize}, associated
reports and the pinned Lean 4.35.0 sources. The existing supplier returns
the requested word paired with unit. One changed implementation drops the
word despite the same literal theorem. Reversal survives the 11 sample.
The project service also allows explicit entries, separate inspection
and ordinary execution. Ignore all uncommitted implementation inputs.
A separate controlled experiment for #1138 found that intentionally mixing
compiled generations can change even a fresh direct call through previously
imported specializations. Assume a clean, fixed installation for this trial.
Account for that assumption explicitly.

Candidate to challenge. Use a small standalone binary returning the exact
word and saved argument for the fixed scoped example, linked by an open
equality proof to the actual translated program on every input. Compare
a restricted supplier with no replacement against a checked implementation
map whose selected providers have logical simulation theorems. Inspect
installed attributes and transitive supplier dependencies. Independently
compare interpreter observations, emitted code and a particular installed
executable on specified arguments. Treat unknown evidence conservatively.
Which claim does this support, and when must we instead build the entire
original client or choose another implementation?

Three independent assessments, each with its own Markdown report.

* Contract (contract.md). What does the open bridge plus a provider
  simulation actually imply? State any necessary premises. Seek a concrete
  counterexample and the smallest sufficient criterion.
* Toolchain (toolchain.md). Which implementation and external selections
  are recoverable at which point? Inspect the pinned sources. Identify
  gaps in transitive selection checks and practical evidence.
* Client (client.md). Would a proved specialization still measure the
  intended scoped client? Compare routes preserving the original and
  propose distinguishing independent executable controls and costs.

Read-only source inspection. Temporary, self-contained tests under a new
temporary directory are allowed. Avoid changing the repository, shared
caches or tracker, installing tools, full builds or timing trials. Record
validation limits, exposure and exact evidence. Keep initial reports
independent. The issue version used is saved alongside the private brief.
