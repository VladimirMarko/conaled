# A suspended row in a depth-first producer

For [#1451](https://github.com/VladimirMarko/conaled/issues/1451), map each
outer value to an independent sequence meaning and then
[concatenate](../../SquareKit/PartialSpine/Concat.lean). This
[flatMap](../../SquareKit/PartialSpine/Flatten.lean) observes the outer
spine in order. An unknown inner end hides the continuation. A known end
opens it. On finite completed lists the result is ordinary list flatMap.

## Why the scheduler agrees

[One transition](../../Applications/Progress/Nested.lean) consults exactly
one machine. An outer yield saves the outer successor and installs an
inner state. An inner yield preserves the outer successor. Discovering
inner completion silently reactivates it. Each silent transition consumes
one pull, including row changes. Only outer completion ends the session.

The observation at a suspended pair is the remaining inner sequence
appended to the meaning of the saved outer state. For the upper bound,
induct on machine fuel and unfold one step of the active meaning. For
the converse, approximate the outer sequence by its finite observations.
At a row, approximate the inner sequence independently. Left continuity
of append lets the inner proof accept any justified continuation. The two
bounds agree even for infinite silence. No common bound on the number of
inner steps is needed.

An infinite first row supplies the whole answer even with a nonempty
outer suffix. An infinite outer stream of empty rows has only the
unknown empty observation. The [examples](../../Examples/Nested.lean)
check both. For an infinite output claim, an invariant and a finite
route to the next yield from each invariant state suffice by
[unfolds](../../Applications/Progress/SequenceTotal.lean). Merely having
total steps or productive outer input does not supply those routes.

## Compiled fragment and prices

Run `lake build Examples.Nested`. Two typed unary terms determine row
length and value. The existing cartesian compiler emits their functions.
A fixed dispatcher uses fetch, wait and send states. It costs one pull to
install the row, one quiet setup pull, one per copy and one to discover its
end. A final fetch discovers outer completion. The proof of completion
covers every input list. A sum consumer after arbitrary cuts totalling
that budget agrees with summing the independent flattened list.

With lengths x and values x+1, [2,1] gives [3,3,2] in ten pulls. Changing
the terms to x+1 and x gives [2,2,2,1,1] without a scheduler change.
Dropping a pending row loses its next value. Adding a wait preserves the
ideal and changes a one-pull observation. The step square preserves
ordered values and the encoded live cursor or halt at every cut.

As in the [typed pull project](language-programme/projects/typedpull.md),
local simulation lifts through a list of budgets. The product layout and
two-source zip selector are specific to that project. The [stack driver](pull-driver.md)
expects that image, including a pair output. Here the list suffix and
tagged row are Lean data and the driver uses host iteration. Neither
stack dispatch prices nor a native performance claim transfer.

For lengths zero or one, selecting on mapped values gives precisely the
[finite producer](finite-producer-fusion.md) output. Its stored evaluator
holds n mapped cells while writing k retained cells. Its direct evaluator
writes neither buffer. Here a paused row can keep a value and count alive
after the map call, and the session collects output before summation.
The earlier release schedule therefore cannot price this driver. The
composition uses no simultaneous feedback or fixed point selector.
