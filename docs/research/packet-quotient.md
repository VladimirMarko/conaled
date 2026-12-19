# Which packet checkpoints suffice?

The [baseline](packet-parser.md) supplied a phase map by hand. We can
derive it from the four ordered productions and the caller's readout.
The important freedom is the readout. Selecting the first witness,
counting all successes and listing them in order can require different
states even for the same words.

## Calculation

[FiniteGrammar](../../Applications/Languages/FiniteGrammar.lean)
takes any finite ordered list of binary words with payloads. Repeated
entries remain separate successes. A missing word has an empty list.
An observer maps lists to results with decidable equality. The payloads
themselves need no equality test. This fragment includes empty words
and excludes infinite parse lists.

1. Strip a prefix from every matching production. Retain the remaining
   words and payloads in order. The resulting residual answers a suffix
   exactly as the full grammar answers the concatenation.
2. For each prefix of each production, tabulate the observer on every
   distinct suffix of a production. Add the empty residual. A long enough
   prefix reaches it, even if the grammar contains no words. This pool
   covers exactly the reachable residuals, with possible duplication.
   Outside the test suite every residual gives the observer of the empty
   list. Hence equal rows mean agreement on **every** suffix.
3. Deduplicate the observed rows and number them. To read a number or
   advance it, find the first matching residual. Read at the empty word
   or strip the next bit and look up the resulting row. The representative
   may differ from the actual residual. Stability under prepending a bit
   to each future test proves that any such choice works. The fallback
   on an invalid number has no correctness guarantee.

[PacketQuotient](../../Examples/PacketQuotient.lean) uses the original
oracle and command driver. The step and readout proofs give
`quotient_correct` for every grammar, observer, word and closed bit.
From an open session a single fully budgeted feed tests any suffix.
Conversely the same live code gives equal replies under all requests,
including unused input and future inspections (`live_iff`). Histories
retain order because each next reply is compared after every prefix.

`minimal_live` compares against any service with the same command square
and a list covering its saved open states. Reading every test from each
saved state must reproduce all distinct rows. `cover` bounds our live
numbers by that row count. This proves the optimum for live summaries.
Closed sessions still carry the phase and closed bit. The result does
not minimize their representation, machine bytes or work.

## Replay and cost

In the [development shell](../installation.md) run

```sh
lake build Examples.PacketQuotient Examples.PacketEdits Examples.DecoderDemand
lake env lean --stdin <<'LEAN'
import Examples.PacketQuotient
open PacketParser PacketParser.Quotient FiniteGrammar SquareKit.FiniteService
#eval (pool (packet true)).length
#eval suite (packet true)
#eval classes (packet true) List.head?
#eval (List.range 4).map fun n =>
  (delta (packet true) List.head? n false, delta (packet true) List.head? n true)
#eval run (quotientService (packet true) List.head?) (0,false) interruption
#eval (classes fork branch).length
#eval (classes fork List.head?).length
LEAN
```

With preference true the tests are `10`, `0` and the empty word. The
four rows have a selected left witness with annotation true in the first,
second, third or no position respectively. In bit order zero then one,
the transition pairs are (3,1), (2,3), (3,3), (3,3). The calculated
number is the old phase **for every word and either fixed preference**.
The six-request replay retains the exact replies and ends at (2,closed).
A change of grammar may renumber every row.

The handwritten body uses four phases, plus a runtime policy register
for exact selection. Here a fixed policy lives in the grammar. The
checkpoint needs one phase number and the closed bit, but resuming
requires the same installed policy. For a fixed packet the phase and
known policy also recover the ordered list, using all four marks at
phase 2 and none elsewhere. Neither path recovers arbitrary dead words.

For four length-two productions, one evaluation of the class list
describes 13 candidate residuals (12 prefix occurrences plus empty),
12 suffix occurrences, three distinct tests and 39 observer cells before
row deduplication. Four rows retain 12 cells, three holding a selected
mark. The hand classifier pays no table discovery cost. These are
logical counts. List scans, repeated evaluation, allocation and captured
payloads cost extra. The current definitions may rebuild lists at every
step. The replay uses host transitions with the command driver. #1477
must derive the typed body, tests and readout, certify the chosen wiring
and separate installation from calls. Keep the original stack route
available while doing so.

## What survives a changed caller?

For the one-letter fork, both words choose left but carry different
annotations. Branch needs three live states, exact selection four.
`weaken` migrates any saved number to a weaker view by reclassifying its
representative. `recode_iff` checks precisely whether the old classes
refine the new ones. On the fork no function of the branch number alone
can upgrade it. Recompile for future sessions and replay the prefix or
supply its missing distinction. On another grammar the lists 012 and
021 agree on count and head yet differ in order. State 4 in the packet
diagnostic breaks factorization over all naturals even though every
reachable code is below four. This is the [reachable-image qualification](language-programme/answers.md)
in a command setting.

[CommandDemand](../../Applications/Incremental/CommandDemand.lean)
identifies future replies with [future edits](../../Applications/Incremental/Future.lean)
by observing the response to each possible next command. Restricting
outputs weakens this equivalence. A summary supports a readout exactly
when equal summaries force equal observations. The general existence
proof chooses a preimage on the range. The finite construction above
instead searches a covering list with decidable output equality.

[PacketEdits](../../Examples/PacketEdits.lean) permits flipping policy
and restarting empty with the current policy. The phase and closed bit
determine all future branch replies and therefore recognition. The
baseline's two finished empty checkpoints agree even on all ordinary
future witness replies. Permit restart and feeding `10` reveals the
policy. A fixed-policy quotient has no authority to forget that edit.

## Transfer to decoding

[DecoderDemand](../../Examples/DecoderDemand.lean) joins the
[complete recognizer](../../Applications/Matroid/CodeMachine.lean)
to [pruned convolution](../../Applications/Matroid/SyndromeEvaluation.lean).
At a fixed cut, two completable prefixes admit the same suffixes exactly
when their partial syndromes agree. A live suffix has length equal to the
remaining width of the word, distinguishing different layers. Invalid
full words and overlong prefixes share the empty residual. The accepting
endpoint contains just the empty suffix. Thus for each order the complete
recognizer has all live vertices plus one dead state. Every live
nonterminal tries two bits, giving twice the state count minus four tests.
This applies to the existing sequential decoder and excludes order search.

For the [17 columns](../../Examples/MatroidBlockOrder.lean) and Hamming
input supported at coordinate 5, both zero and the pair {5,9} satisfy the
checks and cost one. Cost zero would require the invalid input itself.
At cut six in identity order both prefixes reject as words. Eleven zeros
complete the zero prefix and leave the pair prefix invalid. At the terminal
cut both valid words have identical future recognition, while their
assignments differ. The state count gives no tie rule or proof of exact
selection across orders.

If a stronger caller can still query recognition on every suffix, all
old distinguishing tests remain necessary. To keep the quotient, equal
classes must also give equal new observations and stay equal after each
permitted edit. In `overwrite` we retain the first six bits of either
valid word and replace the last eleven with zeros. Only the edited zero
word passes. No function of the terminal recognition residual alone can
implement this edit. Keeping the earlier cut or replaying the prefix
restores the missing distinction. Keep this input and decoder for #1477, #1479,
#1481 and #1487. The latter owns the cap, enumeration and tie checks.
