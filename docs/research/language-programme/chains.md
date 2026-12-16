# Finding a second proof step

A caller with the outer application in mind can already insert
`(along A P x y ?eq v)` in a draft and query the remaining equality.
[One-step search](discovery.md) finds `(symmetry A y x e)` when e
runs backwards. What if the author has yet to choose the outer theorem?

## Scope and checks

[The query](../../../experiments/expressions/chains/chain.py)
starts at a named site and prints direct local matches. It searches
selected signatures from the same inventory. Use positions are one-based
in the flattened import order. A provider line identifies the qualified head
and module for every use of that name in the displayed terms. The
[search tactic](../../../experiments/expressions/chains/Chains.lean)
unifies a fresh telescope's conclusion with the goal, then visits arguments
in declaration order. Each inferred argument must be a named local.
At an open position with a determined type try each local. At up to two
proof arguments also try fully applied selected heads whose arguments are
all locals. Thus the tree may have three heads in two levels.
`--root` and `--child` restrict traversal before any attempts.
Each restricts an entire level to one selected head.

Each successful child continues the parent under the assignments of
that branch. Expressions are checked and rendered before rollback.
Only names of actual locals and selected constants enter candidate
syntax. A printed diagnostic type need not be valid source. The
command changes no file. As with any hand edit use the
[ordinary checker](contextual.md) and check intended arguments separately.

One global unit pays for one head attempt, one local type comparison
or one completed application check, including failed branches and
repeated work. This counter survives rollback. It excludes preparation,
the contextual probe, path reporting and final file checking. It gives
no bound on conversion cost. The default is 1024 units, adjustable
from zero through 4096. An attempted overrun gives a cut even if
some solutions have already appeared. A failed Lean run or unexpected
diagnostic fails the query. A finished traversal still depends on
the unifier, the selected order and the grammar. A local miss can
precede a successful nested proof.

## Discriminating cases

* On the reversed equality the unrestricted search tries 25 heads,
  98 locals and four complete applications. Restricting it to along
  then symmetry takes 4, 42 and 3. Both return alternatives ending
  in u and v. A direct witness w in a [variant](../../../experiments/expressions/chains/Alternative.forms)
  is cheaper and can still be the wrong choice.
* In [the failed branch](../../../experiments/expressions/chains/Rollback.forms)
  the first reversed equality works but leaves P z missing. A limit of
  35 stops after that failure. With the full allowance, 12 heads,
  152 local comparisons and three completed applications find the
  later x branch. Reordering binders and imports retains that solution
  but changes the lookup receipt. Removing symmetry excludes it.
* [Two identical obligations](../../../experiments/expressions/chains/Fork.forms)
  give four ordered choices at positions 7.4 and 8.4. All check.
  Only d followed by e meets the test request. A budget of 40 cuts
  after a proper nonempty subset. Reversing twice in
  [the cycle](../../../experiments/expressions/chains/Cycle.forms)
  returns to the original requirement at 4.4 and stops at the depth limit.
* Even the inferred proposition arguments of [a pair](../../../experiments/expressions/chains/Twice.forms)
  can exceed the local grammar. The [enclosure proof](../../../experiments/expressions/enclosure.forms)
  uses a global carrier, compound predicate, point expressions and
  local function application. Searching the outer transport fails at
  its first argument. Retaining that skeleton and asking only for the
  enclosed proof finds `(enclose p b x h)` in 13 units.

## Held-out change

After freezing the protocol, signatures, checker, search and bounds,
a separate setter supplied [Cascade](../../../experiments/expressions/chains/Cascade.forms),
the [request](../../../experiments/expressions/chains/request) and a
private answer. Only readiness was announced. Three fresh author
contexts ran with GPT-6.3 Astra and high reasoning effort requested.
Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc) checked the entries.
Actual model settings, token counts and elapsed times are unavailable.
Each received the same starter,
request, signatures, example and instructions apart from the available
commands. All could inspect locals or put a new slot in an intermediate
draft. The second and third could also try one-step search. The third
could try nested search. The limit was twelve commands including at most
three submissions. The grader ran the ordinary checker and compared exact
source bytes, requiring fixed spelling and spacing.

| Available help | Input bytes | Actual queries | CLI calls including submission | Lean launches | Feedback bytes |
| --- | ---: | --- | ---: | ---: | ---: |
| Context | 4146 | kept | 2 | 2 | 2193 |
| Plus one step | 4298 | none | 1 | 1 | 1770 |
| Plus nested | 4692 | carried with both heads restricted to along | 2 | 3 | 2521 |

Every author filled both sites and the proposition in one edit. All
passed the first time. No premise drafts, misses, expansion requests or
repairs. They still wrote A and P twice, repeated the intermediate point
and made the same witness choices. The context query confirmed the two
possibilities for kept. The second author went directly from signatures
to source. The third saw four applications and chose the fourth,
using k and v. Only this choice with h retained and P z explicit gives the
[requested file](../../../experiments/expressions/chains/Installed.forms).

Counts cover the five supplied files and feedback from actual commands,
including Lean launches through Python, directly or via Lake. They omit
shell work, inherited messages, repeated reads, reports and support
builds. Setup used existing contextual and discovery support plus
one additional Lean module for nested search. Every author reported
prior exposure to nested transports including an earlier relay exercise,
and familiarity with Lean. The exact new answer and digest were withheld.
This is a transfer of a familiar pattern. It supplies no estimate of
productivity on unfamiliar mathematics or across model versions.

Holding the queried site fixed at carried, inspection prints 397 bytes.
One step takes 50 local trials and returns 1054 bytes including
`A P y z j needs P y`. Nested lookup takes 30 head attempts, 200 local
trials and nine completed checks, returning 1048 bytes. Restricted to
along at each level it takes 5, 110 and 8, returning 751 bytes with the
same four alternatives. The first command runs one Lean process and
the other three run two apiece. Search rechecks context for the entire
draft. The ordinary submission adds one launch in every case.

Keep nesting on request. It can expose a complete term without asking
the author to invent new labels. Here the signatures already sufficed.
When the outer expression carries important data, the skeleton route
also handles terms outside the search grammar.

## Replay

Run the [contextual replay](contextual.md#replay). From the project
root supply the printed directory as `base` to
`bash experiments/expressions/chains/replay.sh "$base"`.
For a fresh query, set `out` to the new directory and run

```bash
lake env bash -c 'cd "$1" && LEAN_PATH="$PWD:$LEAN_PATH" python3 -B chain.py Cascade.forms carried --root along --child along' _ "$out"
```

An open query exits 2. After the trials we reserved 1 for errors, including
malformed options, and kept 0 for help. Add `--detail` to see missing requirements
and unsupported arguments, or `--revision` with a previously printed
digest to refuse a changed file. The digest assumes fixed dependencies
and toolchain. The query never applies the suggested proof.
