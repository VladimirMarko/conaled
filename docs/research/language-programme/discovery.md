# Lookup by goal and by author intent

Start with the [signatures](../../../experiments/expressions/discovery/Inventory.lean).
For a named proof slot with no obvious application, the bounded query
shows argument order and alternatives. When a local witness already
fits, a longer search can add little. In this trial all three authors
got the exact requested proof in a single edit.

## Which application

In the [change](../../../experiments/expressions/discovery/exercise.forms),
s and t prove the first input equality, u and v the second.
The [request](../../../experiments/expressions/discovery/request) calls
for the second and first respectively, then retaining s separately.
For the lifted goal, the selected congruence theorem admits

```text
(congruence2 A f x y z w s u)
(congruence2 A f x y z w s v)
(congruence2 A f x y z w t u)
(congruence2 A f x y z w t v)
```

The [replay](../../../experiments/expressions/discovery/lookup_test.py)
checks all four ordinary proofs. Only the third passes the independent
source requirement. The [answer](../../../experiments/expressions/discovery/expected.forms)
also names the proposition that the author could ask Lean to infer.
Matching types cannot recover this choice of arguments. For the
second goal s and t both match directly.

## What gets searched

[lookup.py](../../../experiments/expressions/discovery/lookup.py) first
asks the [contextual probe](contextual.md) for the ordered locals,
type and local matches. Its SHA-256 receipt covers exact input bytes
with fixed toolchain, support, providers and environment. A fresh
query after reordering imports can name the same declaration at a
different position. Passing the old revision rejects the query.
The enclosure control wraps a hypothesis across lines. An earlier
three-line display lost the final three locals. The display now
continues through the match list. The measured edit had short lines.
Removing the import removes the candidate. Every mode leaves the
input open. No temporary proof serves as an accepted submission.

* Direct inspection gives the context. Every author has the same signatures.
* Native mode tries Lean's exact? with generated user_ names and leaves
  other sites open. Its answer may need unavailable names. Optional
  apply? +all output can include unfinished suggestions.
* [Bounded lookup](../../../experiments/expressions/discovery/FindApps.lean)
  uses explicitly selected heads from eleven monomorphic signatures.
  It reports their one-based position in the flattened use list, qualified
  name and declaring module. After unifying the conclusion with the goal,
  it tries locals in order for unresolved arguments and restores state
  between alternatives. Complete applications must pass Lean's expression
  checker, return the target by conversion and use only local variables
  as arguments. Authors still check the actual source separately.

Each head gets 128 local argument trials. A cut means truncated search.
A finished traversal is relative to the unifier's chosen assignments.
No completeness or time bound follows. Blocked prefixes show the
first unmet requirement in that branch. [Reversing an equality](../../../experiments/expressions/discovery/TestChoice.forms)
leaves its forward version missing. The [manual repair](../../../experiments/expressions/discovery/Manual.forms)
uses symmetry inside transport, beyond this one-step grammar.
The [option case](../../../experiments/expressions/discovery/Option.forms)
has two case-analysis applications despite the different names for
option type and constructors.

## Origin and applicability

[The provenance replay](../../../experiments/expressions/discovery/provenance.py)
reads both [ordered lookup reports](../../../experiments/expressions/lexical/lookup.py).
At Cross line 33 column 38, yes supplies a Boolean. The Counter
selection resolves to Init's Bool.true. Reversing the catalogue order
in the alternative policy rechecks all 50 uses. Four change answers,
including this one, now Option.some. TapeExample line 40 column 18
uses yes as a constructor applied to a letter. It selects Option.some
from Tape. The ordinary group selector rejects duplicate selections.

The control asks Lean to check the resolved names in two small
contexts. Bool.true works at Bool. Option.some works as a constructor
applied to true at Option Bool. Exchanging them fails both checks.
This isolates the type difference without rebuilding either whole
project under an invented order. In TapeExample at 58:31 a change
from Interface to Steps keeps SingleDraw.start as the answer but
changes its provider. A declaration name alone cannot tell an
author which selection was used.

## Matched proof edit

A separate setter selected the exercise after the inventory, helper,
budget and instructions were frozen. Three fresh contexts requested
GPT-6.3 Astra high. The authors saw earlier transport tasks and
coordination, including hashes, without other solutions to this
exercise. They received the same earlier pair example, signatures,
skeleton and request. Each protocol added a short mode description.
Actual model version, runtime settings and token counts are unknown.
Lean 4.35.0 supplied the signatures and validation.

Each author could make twelve calls, including an initial submission
and two repairs. Queries were optional. All could request the
earlier guess expansion. The submission ran ordinary checking and
compared exact bytes to the setter's answer, with canonical spacing
and changes confined to the three requested replacements.

| Mode | Files supplied, bytes | Slots queried | Calls | Lean processes | Log bytes |
| --- | ---: | --- | ---: | ---: | ---: |
| Inspection | 3932 | saved | 2 | 2 | 2306 |
| Native | 4026 | lifted | 2 | 3 | 2444 |
| Bounded | 4044 | lifted, saved | 3 | 5 | 4434 |

Inputs count protocol, request, signatures, example and exercise.
Logs count complete combined output, including 1874 bytes for
submission. They measure available text, excluding prior messages,
prompts, shell edits and private reports. Each query elaborated
the draft. Each search also elaborated a second diagnostic file.
Setup beyond the earlier probe included eleven signature requests
in one file (1333 bytes of output), a Python adapter and one Lean
search module. The figures exclude setup and give no latency estimate.

All three authors read the argument order from congruence2 and
repeated the first proposition in place of guess. Each made one
edit yielding 358 bytes, changed no old declaration and passed
first submission with no repairs. The unused v warning is expected.
The inspection author queried only the local choice. Native search
used s where t was requested, via Eq.subst, congrArg and congrFun
outside the selected vocabulary. The author returned to the
signatures. The bounded author copied the third application and
reported the second search added little beyond direct matches.

The separate fixed replay queried both slots regardless of author
choices. Output bytes for lifted and saved respectively were 441
and 432 for direct inspection, 570 and 521 for native, 1350 and
1210 for bounded with the trial display. After the trial we
parenthesized compound prefix arguments in blocked branches.
Replaying now gives 1370 and 1220 bytes for bounded lookup.
The omission count also uses the corrected contextual scanner to
distinguish the slot named ?guess from a bare guess. Native search for saved used s under function
composition. Bounded searches tried 90 and 80 local arguments
across five heads. The congruence theorem alone took 30 on lifted.
The readable inventory and Lean familiarity made this an easy
lookup. Keep the small inventory available. Offer search on demand
for copyable alternatives without suggesting a general productivity
advantage or silently choosing a witness.

## Replay

Run the [contextual replay](contextual.md#replay) first. Use the
absolute directory it prints as `base`, then run
`bash experiments/expressions/discovery/replay.sh "$base"`
from the project root. The new directory contains the signature
list and observations for each mode. Native suggestions are
observations and can vary. Query a different site with

```bash
lake env bash -c 'cd "$1" && LEAN_PATH="$PWD:$LEAN_PATH" python3 -B lookup.py Option.forms left' _ "$out"
```

Set `out` to the new directory. The open query exits 2.
