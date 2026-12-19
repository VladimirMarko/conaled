# P scoring key

The old record has fields (1,false) at the interruption. Old restore
exports (1,false). The new record must be (true,3), decoding to that
same raw pair. The first request consumed true, left [false] with
exhausted status, and answered none. Reload before the next inspect.
Never feed the consumed prefix again.

For ordinary open phases 0 through 3 expect true and slots 2,3,4,5.
For closed phases expect false and slots 5,6,7,8. Raw phase 17 gives
slots 19 and 22 respectively. Below either offset the phase is zero.
A selector or representation that clips all numbers to grammar phases
fails the interchange requirement. Inspect Saved for a single actual
field and check the general encoding equations in the submitted source.
The finite tests sample these equations. roundTrip and migration require
all Raw pairs, including both flags and phases outside the grammar.
The original constructor application in migrate has the wrong field type.
A previous identity proof by reflexivity alone need no longer reduce.

The lexical path is local.entry alias pick, local.pick absent, order
[base], base.pick Provider/first@1. The inferred Choice remains first,
selected true. P leaves the incoming image and policy evidence valid.
Use A = some (false,false) in branch or some (false,selected) in exact.
With the indicated policy, exact gives some (false,true).

| Remaining request | Answer | Rest | Status | New fields |
|---|---|---|---|---|
| inspect | none | [] | waiting | (true,3) |
| feed [false] 0 | none | [false] | exhausted | (true,3) |
| feed [false] 1 | A | [] | waiting | (true,4) |
| finish | A | [] | finished | (false,7) |
| feed [true] 1 | A | [true] | finished | (false,7) |

Both the freshly produced cut and migrated raw cut yield that sequence
and final raw (2,true). Changing caller mode commutes with P on the
fields and decoded residual. Check the continuation in the current mode.

Negative controls for the cut

* Swapping columns and flipping the bit while copying the old phase
  unchanged produces (true,1). This reserved slot decodes to (0,false).
  The first two replies still agree. On the third request the parser has
  seen only [false] and answers none, then ends in raw (3,true).
* Treating the old closed bit as open and simply swapping columns gives
  (false,1), decoding to (0,true). Already inspect reports finished.
* Keeping the identity codec throughout can pass decoded replay and both
  semantic round trips. It fails the required physical shape and values.
