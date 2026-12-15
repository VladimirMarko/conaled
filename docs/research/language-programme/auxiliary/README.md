# Which proof did the author choose?

An explicit application can disappear from an installed Lean definition.
At `certified` the source supplies `law (leafOf Letter red)`. The installed
argument is a theorem constant. At `reverseWord` the missing application
of `dual` lives inside a theorem parameterized by the local type `X`.

For #1050, keep the [ordinary checker](../correspondence.md) strict.
A named proof is a good author option when the choice should remain visible.
For a reader interested in the exact expression behind the installed call,
offer a separate comparison at an explicit location. Request stronger
evidence if it matters **who introduced the auxiliary declaration**.

## The ambiguity

The [replay](../../../../experiments/expressions/auxiliary/replay.sh)
emits the inline example from [#1042](../sharing/README.md) and compiles it.
It also constructs a second Lean file, taking the explicit named theorem
from a different emission and spelling its name
`user_certified._proof_1`. Both projects use module `Project` in separate
directories. For the second, keep the original inline source as the request.
The second project bypasses ordinary emission for that request.

Both pass the same one-step comparison. Even the printed quotations of
the two complete records are byte-identical (`cmp` on `records`).
Those strings alone give any deterministic classifier the same input.
This control tests the actual printer and comparison, without assuming
the printer is injective or that other environment data agree.
A name convention would misclassify the hand-written case.

For this binary distinction one additional trusted bit would suffice
**once associated** with the exact request, emitted artifact, root, occurrence,
helper and loaded version. For example, record whether the elaborator
introduced that helper for the call. A producer assertion on its own adds
no assurance. Independently reproducing the expected emission already
distinguishes the two Lean files here. That check still needs the link
from the file to what was loaded. If the client asks only for the selected
expression, neither history needs special treatment.

## What the kernel checks

* [Run](../../../../experiments/expressions/auxiliary/Run.lean) proves
  `verdicts` for each trial. The concatenated text reads to the very entries
  used for direct and expanded comparison. The shell checks that the three
  included ASCII fragments reassemble to the requested bytes. Splitting
  affects only the literal proof. The scanner sees a single character stream.
* [ReadOne](../../../../experiments/expressions/auxiliary/ReadOne.lean)
  proves `atSite_sound`. The first matching key must name a definition
  with an explicit body. Earlier entries supply the ordered resolution
  context. The captured definition must have supported metadata and the
  requested type in the existing structural projection. Its projected body
  must match the resolved source body after the specified steps.
* [Match](../../../../experiments/expressions/auxiliary/Match.lean) proves
  `test_sound`. Zero steps give the direct comparison. Each additional
  permit supplies an occurrence path and a name. The snapshot must contain
  a supported theorem at that name with no universe parameters and a
  singleton declaration group. It must be outside the earlier source names,
  and every constant in its projected value must be among those earlier
  names. A source binding cannot be unfolded to hide its identity. A cycle
  through eligible helpers fails immediately. There is no recursive search
  for suppliers of earlier names.
* [Expand](../../../../experiments/expressions/auxiliary/Expand.lean)
  proves `expand_sound` by following application function and argument
  edges and at most one lambda body. At depth zero replace the bare
  constant. At depth one require the helper applied to index zero and
  a lambda with the same projected domain. Place its body under that
  binder. This avoids any general substitution or conversion search.
  Other subterms stay fixed. A permit applies to the current tree,
  one occurrence at a time. [Controls](../../../../experiments/expressions/auxiliary/Controls.lean)
  uses synthetic records to test repeated occurrences, missing, cyclic,
  unsupported and external dependencies, and wrong indices and domains.

[Pick](../../../../experiments/expressions/auxiliary/Pick.lean) proposes
the full installed name at the supplied path, without trying suffixes.
Private names would need their exact installed identity and a readable
theorem value. Do not translate inaccessible names across builds.
The two checked paths are `x` (argument) and `bfx` (body, function,
argument). A rejected expansion reports the request and helper and, when
possible, a differing constant. Diagnostics guide inspection. The verdict
is separately checked on quotations.

The environment lookup, quotation, input selection, byte comparison and
association with installed artifacts are trusted host operations. This
checks one root, using the [existing projection](../../../../experiments/expressions/correspondence/Source.lean)
of expressions, which drops binder names. It assumes well-typed installed
declarations. It does not certify the prefix, check the helper's type against
a separate specification, establish whole-program correspondence or
transfer execution. For dependencies behind a selected reference see
[the supplier comparison](../frontier/README.md).

## Replay

From the repository root on Lean 4.35.0 run
`bash experiments/expressions/auxiliary/replay.sh`. Keep the printed
directory to inspect `Selection.lean`, the generated `Project.lean`,
`records` and the profiler logs. For any emitted case set `p` to its
directory and run
`python3 scripts/forms.py replay "$p/input.forms" "$p/Project.lean" --explicit`
independently. The manual control has no such input.

| Project | Direct | One permit | Parse (s) | Direct (ms) | One permit (ms) |
|---|---|---|---:|---:|---:|
| inline | reject | accept | 1.92 | 122 | 148 |
| reverse | reject | accept | 2.32 | 223 | 290 |
| named | accept | reject | 1.95 | 115 | 111 |
| original | reject | accept | 1.95 | 114 | 143 |
| crossed | reject | reject | 1.93 | 119 | 146 |
| manual | reject | accept | 1.97 | 116 | 141 |

The crossed case adds `other n := law n` to both source prefixes and
changes the installed call to use `other` while requesting the original.
Lean accepts both. The diagnostic reads
`expected AuthorText.user_law, recovered AuthorText.user_other`.
An [inserted endpoint](../reuse/elab.md) that resolves to a different
term likewise remains a difference. No missing argument is inferred here.

These are individual declaration type-checking times from a single warm
rehearsal with `lean -j1 -EhasSorry -Dprofiler=true -Dprofiler.threshold=0`
on `Run.lean`. Parsing dominated both checks. The direct decision uses
one definition. Expansion adds one theorem lookup. The harness captures
both even for the direct control. The #1032 graph proof took about 495 ms
for 43 records per side on a different request. It answers a different
question about suppliers. Neither timing includes compiling the project
or capturing the records. A failed direct comparison alone says little
about whether the proof choice changed.
