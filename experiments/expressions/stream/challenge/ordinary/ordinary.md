# Pulse in direct Lean

## Replay

Use the repository root at the supplied 56403bbb baseline and the
directory containing the frozen support oleans and the two new Lean files.
For this trial the commands are

```sh
D="$PWD/.git/conaled/tasks/1109-stream/ordinary-work"
direnv exec . lake env bash -c 'cd "$1" && export LEAN_PATH="$PWD:$LEAN_PATH" &&
  lean -j1 -EhasSorry --run Pulse.lean 3 0 00 &&
  lean -j1 -EhasSorry -o Pulse.olean Pulse.lean &&
  lean -j1 -EhasSorry PulseChecks.lean' _ "$D"
```

```text
prefix right factors [] last 1, remaining 2
resume left factors [1, 1] last 1
```

`Pulse.lean` alone adds the runnable entry and universal proof.
`PulseChecks.lean` imports it for additional proofs and has no role
in execution. Run the unchanged `Direct.lean` separately as before.
Each script has its own top-level `main`.

## How the count reaches the witness

`main` runs `Pulse.entry` with `AuthorProject.run`. The entry retains
`PrefixTrial.parse` and `PrefixTrial.showResult`. Its `Pulse.run` passes
`PrefixTrial.compiled Pulse.choose Pulse.move Pulse.start` to
`PrefixTrial.deliver`. Each request begins at zero in `Fin 3`. The
false branch of `Pulse.move` increments modulo three and the true
branch returns zero. Inducting on the bits consumed, the value is
the length of the current trailing run of zeroes modulo three.
`Pulse.choose` tests for one. After a reset the next zero thus selects
right. The private `Pulse.reset` checks the reset for arbitrary surrounding
chunks, including words for which no tag is observable.

`LanguageWitnesses.mark` steps on a trie edge only. Its output applies
`LanguageWitnesses.choose` to the current tag and the single inner decision.
`LanguageWitnesses.read_mark` and `PrefixTrial.selection` identify the tag
with the choice after a left fold and the payload with the exact
`compileProofParser sequence` parse. By `List.foldl_append` the suffix
starts from the prefix count. Neither star factors nor the split nor a
read consumes an extra bit. Both copies share `PrefixTrial.parsed`.
`PrefixTrial.parsed_exact` connects the fold to the selected parser.
A success retains the whole split and ordered factor witnesses, even
empty factors. For this grammar `PrefixTrial.inspect_injective` also
establishes that the displayed record data determine the decision at
a fixed word.

`Pulse.law` applies `PrefixTrial.delivered` to every request without a
fit or acceptance assumption. Its right side `Pulse.expected` is
`PrefixTrial.fromStart` with `PrefixTrial.decideWord` at the same
policy. Equality includes the original request and the optional function
on **all** legal suffixes. `WitnessTrie.resume_exact` and
`WitnessTrie.exhausted` govern the residual. A fitting rejected prefix
retains it. By `PrefixTrial.answer_exact`, an over-budget query gives
`none`, a fitting rejection gives `some none`. The checks `resumed`,
`rejected` and `exhausted` use both public equalities with a suffix
different from the request's empty display suffix.

`LanguageDerivatives.selected_recognition` and `recognize_resumed`
give grammar recognition on erasing the selected decision with
`Decision.test`. This discards which side succeeded. On runs of zeroes,
lengths 0, 2 and 3 select left and length 1 selects right.
Lengths 0 and 2 need different memory since extending each by
one zero gives opposite tags. Length 1 already differs from both on the empty suffix.
Thus even the three accepted prefixes of lengths 0, 1 and 2 require
distinct states in a tag machine with sufficient budget.

## Replacement

`PrefixTrial.expression n` installs `PrefixTrial.packet n` with
`LanguageWitnesses.IndexedCompositional.localTerm`.
`PrefixTrial.repeatLast n` uses the newest variable twice, once
under star and once as the final token. The binding uses `push`.
The following laws are in `LanguageWitnesses.IndexedCompositional`.

* `Agrees` requires the same language and depth and equality of selected
  decisions for every target assignment and every fitting word.
  `local_replace` uses this on the newest variable, reflexivity on
  older ones and `replace` for the entire context. Lookup extensionality
  turns these hypotheses into equality of folded tries.
* `instantiate` transports agreement along any common outer substitution.
  For two substitutions, `replace` uses pointwise `Agrees` on their
  images. `local_bind` moves a substitution through the binder,
  substituting in the value and lifting in the body. `lift` retains
  the newest variable and weakens substitutions for older ones.
  This syntactic equality needs no semantic premise.
* The private `Pulse.nested` compares substitution after binding with
  substitution inside the alternative binding. It composes the above
  laws at this repeated body, then rewrites the inner tree under the
  same marking machine. `Pulse.replacement` specializes to identity
  substitutions. At every budget this gives equality of the compiled
  trees, hence also of every delivered residual by congruence.
  Here the substitutions are endosubstitutions on source leaves.
  The supplied binder laws also allow changed contexts.

These are sufficient hypotheses. Agreement only at one interpretation
does not discharge the open `Agrees` premise. A Boolean recognition
comparison alone loses the selected witness. For a **fixed** inner trie,
`LanguageWitnesses.marked_eq` characterizes changes to the outer
policy by tag agreement on successful words within budget. It cannot
detect different reset behavior on rejected words. The reset check
therefore concerns the transition itself.

## Work log

I had the public brief, the direct support sources and oleans,
repository guidance, and inherited coordination messages about related
project work. I had no prior view of a solution to this trial or its
private test data. I used the supplied Lean dependencies and development
shell. No outside assistance, additional tool development, shared build,
or baseline edits. All additions were ordinary Lean and this note.

1. I read the support declarations and ran `Direct.lean 3 0 00` as the
   negative control. It selected right again on resume. This isolated
   the needed change to the outer memory.
2. The first implementation in `Pulse.lean` passed the public example.
   With `3 1 00` both observations rejected. With `2 00 0` only the second
   exhausted. With `1 00 -` both exhausted. With `0 - -` both selected
   left with no factors and last size zero. With `4 000 0` the tag
   changed from left to right.
3. I compiled the entry and checked the companion proofs on the first
   attempt. There were no failed Lean proof attempts. I printed the
   installed entry, run, move and expression and checked `#print axioms`
   for the law and six companion theorems by appending the commands
   to the companion source on standard input. Only subsets of
   `propext`, `Classical.choice` and `Quot.sound` appeared. The
   coordinator owns independent replay and the exhaustive audit.

Elapsed time was roughly three minutes including the initial reading.
The timestamped interval from the end of the baseline reading to the
report and final replay was about two and a half minutes. These are
wall-clock estimates for this submission only.
