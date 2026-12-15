# What must an author choose twice?

The [local choice issue](https://github.com/VladimirMarko/conaled/issues/1099)
asks whether someone can protect particular choices in an assisted
proof for less effort than writing an independent reference. The
[pointwise crossing](../omit/README.md) used a 674-byte reference.
The interchange of two equally typed witnesses preserved the result
and type. The reader, inference engine, recovery and installed
environment make different observations. Distinguish evidence of
what a pipeline did from evidence of what someone wanted it to do.

Consider an optional list of local requirements separate from the
assisted proof. A requirement could name a declaration, identify
a binding occurrence, follow a call to a specified argument and
constrain an operation, its level instantiations or the exact proof
supplied there. Verify the selected requirement independently on
ordinary expansion and on the installed declarations. Another
possibility is to derive the list from a reviewed first installation
and check only future edits. The author can also omit less and
write explicit arguments, or continue to supply an independent
expansion.

Keep ordinary code available and account for authorship, initial
review and ongoing edits separately. Test equal types, nested
binding, changes that preserve conversion, disappearing and repeated
uses and an unobserved change. Reuse existing mathematical and
executable results where they fit. Avoid assuming that the language
will keep this syntax or that all proofs should preserve identity.
The same term at two positions may require different decisions.

* Contract. Which properties can be guaranteed about the selected
  argument, including shifts under a new binder, and which depend
  on unchecked links? Look for a concrete false acceptance.
* Author. Design a use and an edit for which the author can state
  and maintain the desired distinction, with realistic setup,
  diagnosis and repair costs. Find a case where the resulting
  freedom or strictness is undesirable.
* Alternative. Try the strongest small alternative, including no
  new marker language. Compare protection against the same edits.
  Identify where general checking is necessary and where an
  independent complete comparison says too much.

## Evidence and scope

Use the conaled tree at 5b5a74ecd6157e74e56b1276267d90e6054f5775 for all source paths.
Inspect `experiments/expressions/omit` including `transfer` and the
corresponding reports under `docs/research/language-programme/omit`.
See `docs/research/scoped-editing.md` and the selected occurrence
examples in `Examples/ScopedSites.lean`. Compare
`docs/research/language-programme/projects/entries.md` for the
different question of protecting a top-level reference.
The task specification was captured from #1099. The design above
is a proposal. A negative result or smaller alternative is useful.

These perspectives separate validity, actual usability and the
decision to introduce a new facility. Each agent may inspect the
pinned tree and run isolated local examples in its own temporary
directory. Leave the repository, builds, issues and other sessions
untouched. Save the three reports as contract.md, author.md and
alternative.md beside the brief, each by its named reviewer.
No shared drafts, no recursive delegation. Record prior exposure,
limits and the commands needed to reproduce any experiments.
