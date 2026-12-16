# Finding data for a proof application

The [bounded search](chains.md) gets stuck on the left half of
[the enclosure proof](../../../experiments/expressions/outline/Outer.forms).
Transport along agreement needs the predicate `(Inside (image p b))`
and the old point `(point p x)`. Neither is a local variable.

**When you know the operation**, try the partial application first.
In [Both.forms](../../../experiments/expressions/outline/Both.forms)
the endpoints are pinned. Inspect the equality at `eq`, write
`(agree x)` and ask for `enclose` at `inner`. Even the source endpoint
can be left to ordinary elaboration. In
[Complete.forms](../../../experiments/expressions/outline/Complete.forms)
the completed equality fixes the omitted argument and the expansion
tool returns `((point p) x)`. This needs no new search machinery.

## Where to look

With just the outer site, try two optional flags on
[chain.py](../../../experiments/expressions/chains/chain.py).
The original search remains available without flags.

* `--pool` walks the goal and local types. It records selected constants,
  applications and their prefixes, including the predicate above.
  It skips binder bodies, even if the bound name is also an outer
  name as in [Escapes](../../../experiments/expressions/outline/Escapes.forms).
  At argument five the attempted source points x and `(point q x)`
  both leave an unsupported equality. The old point occurs only under
  a binder.
* `--apply agree` includes that walk. At the local function it also
  tries every local as a single argument. The proof `(agree x)` and
  subterms of its instantiated type supply the missing evidence and
  old point. There is no iteration on these additions. The mode expects
  a syntactic function type and proposition-valued applications.
  With x and z available in [Move](../../../experiments/expressions/outline/Move.forms),
  only the branch using z finishes. With two proofs for x in
  [Twin](../../../experiments/expressions/outline/Twin.forms),
  the command returns both alternatives.

The [tactic](../../../experiments/expressions/chains/Chains.lean)
renders only supported local and selected names with explicit applications.
It drops unresolved, admitted and loose candidates and suppresses structurally
repeated additions. Inferred nonlocal arguments must occur in that collection.
At each open domain the tactic applies preceding assignments before comparing
both locals and additions. As before, child proofs can fill at most two
positions in the root. A miss, even with a finished traversal, is inconclusive.
Use `--detail` for origins, application prefixes and stops. To pin an argument,
put the intended prefix and fresh labelled premises in a draft, then inspect
the new goal. Recompute after edits. The set of terms and their order can
depend on a changed type even when the requested conclusion looks identical.

Each visit to a type fragment and each local function trial costs one
unit from the same limit as heads, probes (type comparisons) and completed
application checks. This includes failed attempts. Duplicate counts are
descriptive. Walking and rendering a large term, scanning the collection,
checking the function application, conversion, diagnostics and final file
checking have no separate unit charge. The limit bounds enumeration events.
It gives no time or memory guarantee.

| Site and policy | Visits | Function trials | Duplicates | Heads | Probes | Checks | Complete terms |
|---|---:|---:|---:|---:|---:|---:|---:|
| Outer literal | 23 | 0 | 2 | 3 | 60 | 0 | 0 |
| Outer with agree | 38 | 6 | 7 | 5 | 162 | 2 | 1 |
| Twin with agree | 43 | 7 | 10 | 5 | 168 | 4 | 2 |
| Dock literal | 28 | 0 | 5 | 11 | 320 | 0 | 0 |
| Dock with inspect | 38 | 9 | 6 | 13 | 504 | 2 | 2 |

The enclosure trials restrict root and child to along and enclose.
Dock restricts only the root to along.

## Independent transfer

We froze the search, prompts and three assistance conditions before
a separate session supplied the [task](../../../experiments/expressions/outline/request).
It sent hashes only. Three fresh agents were requested with GPT-6.3
Astra high, one per condition. Actual model settings were unavailable
for independent verification. The checks used Lean 4.35.0. The agents
inherited related equality transport
examples and reported that Lean familiarity helped with dependent signatures.
None reported seeing this solution. This is a small transfer check with
prior exposure. It cannot isolate model, language or training effects.

All received the [390-byte exercise](../../../experiments/expressions/outline/Dock.forms),
332-byte request, [1,333-byte signatures](../../../experiments/expressions/outline/signatures)
and commands for goal inspection, expansion and submission. Each had twelve
calls including at most three submissions, stopping on success. The grader
ran ordinary Forms checking and compared exact source to the independent
answer. All wrote [the same 443 bytes](../../../experiments/expressions/outline/Delivered.forms)
in one edit and passed on the first submission. No one used expansion.

| Available help | Instructions (bytes) | Additional input | Queries used | Extra reply bytes | Lean launches including submission |
|---|---:|---|---|---:|---:|
| Ordinary | 2065 | none | none | 0 | 1 |
| Partial proof | 2065 | 435-byte skeleton | none | 0 | 1 |
| Partial proof and extended search | 2688 | same skeleton | literal pool once | 2268 | 3 |

Counts cover the supplied files and recorded commands. Each submission
returned 1841 bytes. We did not measure tokens or compare times.
The ordinary author supplied the transport and repeated ship in the
source endpoint and proof. [The skeleton](../../../experiments/expressions/outline/Route.forms)
already supplied the head, type, family and endpoints. The two remaining
slots required `backup` and `(inspect ship)`. Choosing the route and
inspection was unavoidable under the requested witness policy.
The last author saw the right missing premise in the detailed stops,
judged it redundant and wrote the application directly.

After the submissions we ran the frozen engine with `--apply inspect`,
then `--apply reserve`. Each returned two answers in declaration order,
landing then backup. All four pass ordinary checking. Only backup with
inspect satisfies the request. The released opt-in display names the
comparison counter probes instead of locals to include the additions.
Keep the partial proof as a low-cost option and expose application search
on request. These runs show no reduction in repair attempts.

## Replay

Run the [chains replay](chains.md#replay) first. Set `base` to its printed
evidence directory and run from the project shell.

```bash
bash experiments/expressions/outline/replay.sh "$base"
```

From the project root set `out` to the new evidence directory. The following
query leaves the slot open and returns status 2 even with candidates.

```bash
lake env bash -c 'cd "$1" && LEAN_PATH="$PWD:$LEAN_PATH" python3 -B chain.py Dock.forms goal --root along --apply inspect --detail' _ "$out"
```

The [controls](../../../experiments/expressions/outline/test_pool.py)
repeat the comparisons and check the selected spelling, stale revisions,
invalid functions and exhaustion. The author sessions are historical.
