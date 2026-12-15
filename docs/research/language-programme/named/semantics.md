# #1049 · Semantics of named program uses

**Retain named rows for the trial. Check the selected edges before erasing
names.** At `980efb02`, `scripts/forms.py` already emits references to earlier
declarations. Under `experiments/expressions/`,
`correspondence/Source.lean` checks ordered resolution and explicit authored
proof bodies against the supplied capture. In `family/ReadPlan.lean:37–67`
each constant then becomes a recursive visit to its body. The result
forgets its name. The existing `Tree` is a useful semantic projection.
It cannot answer which equal definition an author used.

## Two independent checks

* Keep `checkWith`, including checks on unused declarations. Restrict the
  *program grammar* check to definitions reachable from `example`. Process
  earlier definitions first. For each row compare its ordered constructor
  and reference occurrences with its resolved source body. Check each use
  against its target's declared context, including on a cache hit.
  `cat` and the seed preserve depth, the body adds one and `outer` takes
  its argument one level down. Thus `inner` requires one slot both as the
  nested seed and beneath `outer` in the two-slot body. Retain that
  weakening. A direct use at depth two must fail.
* Inspect the **installed** selected definitions, including the root,
  against these rows. Check actual constant targets, ordered children and
  scope indices under a one-to-one source-to-selected name map, without
  unfolding aliases. A correct manifest alongside
  miswired definitions would pass a manifest-only check. Change just the
  selected `row0` right edge from `twin` to `alias`. Both denote `xref`,
  so every row encoding equality can still hold. Require rejection.
  Apply the same edit to source, project and selection together and require
  acceptance with a changed right edge. Keep both child positions even
  when equal. A revision, containing declaration and child path identify
  a written use. Longer paths through references can describe individual
  expansions on demand. Reject stale edits or transport their links
  explicitly as in #1012 and `docs/research/linked-repair.md`.

## Agreement and execution

Propose proving by dependency order and local syntax induction that
erasing references gives the old reader's exact tree whenever its fuel
covers the longest path. Count both constants and constructors. With the
brief's two direct aliases, the seed path costs
`2 + 2(N+1) + 3` visits including the root reference and input.
At 64 this exceeds 128. The separate per-form budget in
`correspondence/Reader.lean` sees shallow bodies. Compare small trees
including explicit weakenings and test the fuel boundary with a linear
alias chain. Avoid running the expanded reader at the boundary on doubled
rows. Derive each authored encoding equality from its children's by
congruence, then use the root equality in `Installed.Matches`.

Keep `selectProgram`'s invocation and explicit law checks, and
`law/Recovered.lean:16–27`'s inspection of the actual proof application.
Redirect to a second proof of the same proposition to test this last
check. For the specialized emitter keep `sharing/InstalledShare.lean`'s
separate recipe equation and all-input, arbitrary-tail execution claim.
A lawful handler can use the wrong count.

**Share open computations first.** For each row establish agreement
with `Tree.read` for every assignment at its depth. With two leaves in
`law/author.forms`, addition and input length one, at N = 0 the first
outer slot is 4. The nested seed is 5. Its body adds that same 5 twice
to 10, yielding 20. The next outer slot is therefore 20 and the same
`inner` now yields 21, giving final length 84. Caching by name and depth
would retain 5. Test this small case and use a bounded modular observation
for the large one. Agreement on the relevant
assignments with fixed operations, action and row semantics suffices for
value reuse. For structural reuse, #1032 (`frontier/Compare.lean`) instead
shows sufficiency of preserving the source lookups and every listed
dependency lookup for fixed roots and an empty endpoint list.

This is source inspection and paper reasoning. No builds or measured
large-case claims. Capture fidelity and the link to the actual loaded
module remain host obligations. I had no prior work on this proposal.
I saw the shared brief and earlier coordination messages about related
experiments, and no other assessment drafts.
