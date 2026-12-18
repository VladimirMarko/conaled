# A parser that can answer again

For [#1450](https://github.com/VladimirMarko/conaled/issues/1450) the
reference is [native parsing](../../Applications/Languages/Parser.lean)
from the beginning of the accumulated binary word on every request. The
[service](../../Applications/Languages/ParserSession.lean) instead retains
a derivative. Both obey the same request policy.

* Feed consumes at most the budget in letters. A live request with leftovers
  reports exhaustion and returns those letters. The caller must offer them
  again to consume them. Exactly spending the budget with no letters left
  reports waiting, as does inspecting a live session.
* Finish takes the current decision as final. Later requests report finished,
  return all supplied input and leave the cursor unchanged.
* Every reply includes the exact selected decision at its consumed word.
  Failure now can become success later. Permanent rejection quantifies over
  every suffix. The service does not attempt to decide this property.

[Try the checked client](../../Examples/ParserSession.lean) with
`lake build Examples.ParserSession`. Offer true then false together to the
two-letter parser with budget one. Inspection sees a negative result.
From this checkpoint the returned false completes the word, while a new
true fails. Other checks cover an empty nullable star, the chosen left
injection of an ambiguous union and opposite selected witnesses with
identical recognition. This last distinction also matters when
[compressing marks](language-programme/tagmemory.md).

## What survives a change of state?

A cursor carries the function prepending the consumed word to any future
suffix. A derivative changes this function by precomposing one list
constructor. The parser index then matches by computation. Its invariant
identifies every future decision with full replay. The dependent read gives
a decision at exactly the cursor word. To use a single reply type for all
requests, pair the word and its decision in a dependent sum. Consumers
expecting a specific index can check equality and transport the answer.
A mismatched index returns none even for a successful parse.

The square forgets the derivative and retains the word and closed bit.
It preserves the entire reply. Induction gives identical answers and
corresponding checkpoints for every request list from every valid cursor.
Feeding any partition gives the very same cursor as feeding its concatenation.
Re-offering a cut suffix with sufficient budget recovers the uncut cursor.

[The finite service laws](../../SquareKit/FiniteService.lean) adapt the
[clock study](clock-observations.md) to separate state, command and reply
universes. Parser syntax lives one universe higher than words. The finite
run needs only total transitions and lists. The separate whole-behaviour
argument uses the final object of replies indexed by a history and next
command in Lean types. Uniqueness uses function extensionality. The square
does not automatically cover a protocol where even the available next
commands vary with history.

## Cost boundary

One consumed letter invokes one derivative. A cut avoids deriving the old
prefix again. Constructing the reported word, interpreting the residual,
nullable tests and traversing the input are unpriced. This representation
can retain unbounded history. A [stored binary tree](retained-parser-snapshots.md)
answers exactly the same decision within its depth by the snapshot theorem.
Its eager derivative and cell counts, and the [complete workload model](complete-parser-workloads.md)
for restricted transports, do not price general service execution.
