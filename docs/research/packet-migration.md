# Can this checkpoint cross a grammar change?

The [blind maintenance trial](packet-maintenance.md) raised two questions.
Does the old state determine the new one? Does the answer still work
if the operator interrupts again? The baseline supplied proofs for its
fixed phases and migration. In the harder trial, two authors independently
proved the extra interruption law.

Here is a calculation for finite ordered grammars with Boolean letters,
total observations and known disk formats. Use the
[current parser](../../Examples/PacketMigration.lean).

```sh
lake build Examples.PacketMigration
lake env lean --stdin <<'LEAN'
import Examples.PacketMigration
open PacketMigration PacketParser.Quotient PacketReplay FiniteGrammar.Migration
#eval (List.range 5).map (plans (packet false) extension .exact)
#eval conflict (packet false) Mode.branch.view extension Mode.exact.view 3 5 0
#eval checkpoint
#eval upgrade extension .exact checkpoint
#eval installed (true,5) (PacketParser.interruption.drop 1)
#eval installed (save checkpoint) (PacketParser.interruption.drop 1)
#eval (List.range 4).map (closed fork further .exact)
LEAN
```

## What a stored phase determines

Take the final policy of the two-stage lookup experiment. The old
selection prefers false. The caller sees only the branch. The new
grammar prepends a rule for 00 returning (true,true), changes the
preference to true and the caller wants the exact mark. Interpret
the consumed word again under the new grammar. Leave old replies
alone. The caller owns any unread chunk.

| Old phase | Possible new codes | Decision on an open record |
|---:|---|---|
| 0 | 2 | Save (true,4) |
| 1 | 3 | Save (true,5) |
| 2 | 4 | Save (true,6) |
| 3 | 5, 0, 1 | Reject without more evidence |
| 4 | none | No such old history |

The order of presentation of the possible codes is incidental.
With just the annotation and observation change the four old phases
would remain numbered 0 through 3. Prepending the rule even changes
the number of the empty history.

[GrammarMigration](../../Applications/Languages/GrammarMigration.lean)
enumerates every prefix of a word produced by either grammar and one
word longer than all of them. Outside those prefixes both residual
grammars are empty. This proves `covers`. Keep pairs reached by the
**same** word. A Cartesian product of separately reachable residuals
could wrongly refuse a valid migration.

Given a request on new residuals, `options` filters these probes by
old code, computes the requested value and removes duplicates. No
equality test on grammar witnesses is needed. `mem_options` identifies
the result exactly with the set obtained from all finite words.
By `singleton`, one answer is justified precisely when the old code
is reachable and that answer is forced. This changes
[`recode_iff`](../../Applications/Languages/FiniteGrammar.lean) in
two ways. The productions themselves can change, and the result can
be partial even on reachable old codes.

For live continuation use the new future code. Equality of those
codes means agreement after every suffix. Two different codes in
the result justify an executable explanation. `conflict` takes the
two codes, finds a word for each, then a suffix distinguishing them.
`collision` proves what the returned triple means under membership
and inequality. Its defaults have no authority on other inputs.
In the example, 000 and 0 have old phase 3. Both still reject on
inspect. Appending 0 succeeds only from the latter. Even a perfect
disk decoder cannot recover that distinction. The result rules out
a total converter from old phase alone.

## Closing changes the question

In a second grammar the words 0 and 1 give the same old branch.
After a change both have exact mark (false,true), but only one of
them can extend to 11. Live phase 1 therefore allows new codes 1
and 3. A closed caller can ask only for the frozen answer, rest and
status. Its options give a single mark. `close` compares a constant
answer register with the independent command oracle for every
subsequent request list, including closed feeds. No word or physical
new phase can be reconstructed from that mark in general. Reopening
or inspecting the exact new phase withdraws this permission.

## The installed route

The [stored service](../../SquareKit/StoredService.lean)
decodes once per batch and saves the final register. A left inverse
on logical states suffices to split any run into two batches. The
intermediate save is read immediately. There is no requirement that
a malformed physical record survive normalization. `stored_cuts`
combines this split with the command square. The two harder trial
authors no longer need to derive the append law independently.

`across` starts with a prefix executed by the old compiled image.
Its replay theorem supplies the old phase and the closed bit.
`accepted` uses the singleton proof to replace the phase, preserving
the bit. The new image comes from the ordinary direct compiler.
Its checked local square and the new storage round trip give ordered
replies and the exact new saved state even across a second interruption.
The source side mentions the old word. Neither the executable converter
nor the resumed batches receive it.

The old prefix consumes the first bit of 10 and saves (1,false).
Use the open-bit and slot offsets from provider P in the trial.
The upgrade gives (true,5). Re-encoding the old phase without changing
its meaning would give (true,3). That already changes inspect.
After the remaining five commands, the upgraded path has seen the
exact mark (false,true) and saved (false,9). The stale path misses
the packet and saves (false,10). The service requires authenticated
old semantics and a known version. It cannot infer the version from
two fields that admit different interpretations.

## When to use the calculation

Here the old four and new five productions all have length two.
Their 27 prefix occurrences reduce to five prefixes. One dead word
gives six probes per query. The ambiguous phase selects three probes.
Finding two witnesses takes at most two more passes over the six,
then a scan of the new suffix suite. These are outer iteration counts.
Each code computation uses the grammar and its profiles. The direct
definition can repeat that work. Cache a checked table for repeated
upgrades only after accounting for setup and invalidation.

Store one bit and one number per physical cut plus the installed
image. An accepted batch adds a restore and a save. The split proof
does not remove these operations. A codec-only change with a known
interchange phase is cheaper to implement with the ordinary round
trip. Recompute options after a change to either grammar, view or
numbering rule. Keep the codec proof separate. Authentication, disk
versioning, storage layout, the desired observation and the choice
to retain extra history before a split are still external inputs.
