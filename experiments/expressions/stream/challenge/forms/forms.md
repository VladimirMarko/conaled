# Pulse in the author project

## Replay

From the frozen repository root, point D at the supplied support directory with the original sources, oleans and the new files together.

```bash
D="$PWD/.git/conaled/tasks/1109-stream/forms-work"
direnv exec . lake env bash -eu -c '
  D="$1"
  export LEAN_PATH="$D:$LEAN_PATH" PYTHONDONTWRITEBYTECODE=1 TMPDIR="$D"
  tool() { python3 scripts/forms-project.py "$@"; }
  tool run "$D/Pulse.forms" pulse 3 0 00
  tool run "$D/Pulse.forms" pulse 2 1 00
  tool run "$D/Pulse.forms" pulse 4 00 00
  tool run "$D/Stream.forms" stream 3 0 00
  tool inspect "$D/Pulse.forms" "$D/Pulse.expected"
  tool check "$D/Pulse.forms"
  tool check "$D/PulseCases.forms"
  tool check "$D/PulseReplace.forms"
' _ "$D"
```

The first run printed

```text
prefix right factors [] last 1, remaining 2
resume left factors [1, 1] last 1
```

On the same request the unchanged stream chose right on resume. The second pulse run rejected the prefix with one bit remaining, then exhausted the budget. The third chose left after two zeroes and right after four, with factors [1] and [1, 1, 1] respectively and final size one in both cases. Use `-` for an empty chunk.

## What runs

* In `Projects.P_PulsePolicy`, `user_start` is zero, `user_move` updates a natural number and `user_choose` compares it to one with `Nat.beq`. The `byBit` arguments are in false, true order. Red (0) takes successor modulo three via `Nat.mod`. Blue (1) returns zero for every input state, even if the prefix rejects. The checked equations `user_first`, `user_second`, `user_wrap`, `user_reset`, `user_atStart`, `user_atOne` and `user_atTwo` show closure on 0, 1, 2 and the tags there. Induction on consumed letters therefore gives the number of trailing zeroes modulo three. On accepted prefixes of lengths zero and two the current tags coincide but appending one zero separates them. The length-one prefix already has a distinct tag.
* The original `Projects.P_Pattern.user_term` applies `LanguageWitnesses.IndexedCompositional.localTerm` to `Projects.P_Pattern.user_choose` and `Projects.P_Pattern.user_body` at the same depth. The former builds the epsilon-or-zero token. The latter uses `PrefixTrial.Author.bound` twice, under star and as final operand of concatenation. This token choice is distinct from the outer tag. Both tags wrap the very same selected inner decision.
* `Projects.P_Pulse.entry_pulse` installs `Projects.P_Pulse.user_run`, `Projects.P_Pulse.user_expected`, `Projects.P_Pulse.user_law`, `PrefixTrial.parse` and `PrefixTrial.showResult`, in order. The six names in `Pulse.expected` passed inspection. This check concerns the entry fields. The bodies printed by `check` show the actual policy, tree, and proof references. The entry inspector alone would miss a redirect inside a referenced definition.
* `user_run` uses `PrefixTrial.deliver` on `PrefixTrial.Author.build`, which folds the shared tree with the target algebra and `unfold`, initializes `LanguageWitnesses.Marked.mk` afresh, and realizes `LanguageWitnesses.mark` by `LanguageWitnesses.IndexedCompositional.machine`. Only a letter transition changes the count. `machine_lookup`, `LanguageWitnesses.read_mark` and `PrefixTrial.selection` expose a single left fold over the word. Splitting that fold at the chunk boundary passes the prefix state to the suffix. Reading a decision, substituting a token, splitting, or factoring never calls the transition. `LanguageWitnesses.choose` injects the existing successful witness into the selected summand without rebuilding the split or the ordered list, including any empty factors.

## Scope of the proof

`user_law` applies `PrefixTrial.Author.sound` with `Projects.P_Pattern.user_exact`. The latter identifies the folded source with `compileProofParser` at every depth. The adapter uses `recovered_tree` and `parsed_exact` to identify the target with the compiled machine. Then `PrefixTrial.delivered` uses `selection` and `correct`. For every request the conclusion unfolds to equality of the entire dependent result with `PrefixTrial.fromStart (PrefixTrial.decideWord choose move start) r`. There is no input validity hypothesis. The result retains the request and, exactly when the prefix fits, a function on every suffix with a proof of its remaining length bound. This includes rejecting prefixes. `WitnessTrie.resume_exact` gives lookup on the concatenation and `WitnessTrie.exhausted` handles overflow. `PrefixTrial.answer_exact` gives the displayed observation for any suffix. `PulseCases.forms` applies the entry law through `ask` to three suffixes of one request, to a rejected prefix with two fitting suffixes and one overflow, and to an overlong prefix.

`LanguageDerivatives.selected_recognition` erases each exact decision to recognition of the full grammar. `recognize_resumed` does so after a fitting prefix and suffix. Neither Boolean result can distinguish the two injections. `PrefixTrial.inspect_injective` instead recovers equality from the detailed record at a fixed word. The law proves equality before either observation.

## Substitution

`PulseReplace.forms` proves `Projects.P_PulseReplace.user_replaced` for an arbitrary family of token trees at the same language and depth as the original, assuming `Agrees` with the original token at every depth. The following steps explain where the assumptions enter.

1. In `Open.lean`, `Agrees` compares exact lookups under every assignment to the free leaves and every word within the index bound. `replace` turns pointwise agreement of substituted leaves into equality of their folded assignments by trie extensionality and applies `Term.fold_bind`. In `Scope.lean`, `local_replace` uses this for the repeated body. At the newest leaf it needs the token hypothesis, at other leaves reflexivity suffices. Repeated occurrences need no linearity assumption.
2. For any further well-indexed substitution σ, one can first replace locally then use `instantiate` on the result. In the other order, use `instantiate` on the token hypothesis and `local_replace` on the body substituted by `lift σ`. Universal assignment quantification covers the assignment induced by folding σ. `local_bind` identifies the two orders on each side by `Term.bind_assoc`. The lift preserves the newest leaf and weakens every older image via `More.other`, preventing capture. These are the supplied checked laws in `LanguageWitnesses.IndexedCompositional`. This argument compares two ways to perform the same scoped substitution. It does not assume arbitrary substitutions commute.
3. `user_replaceAt` specializes local agreement to `unfold`, obtains inner trie equality by `WitnessTrie.ext_lookup`, then applies congruence of the fixed outer pulse machine. `user_sameBuild` uses agreement at every depth to identify the whole compiled family. `user_replaced` transports delivery and applies `user_law`. `user_nestedResult` checks the premise on a token returned through an additional local binding. The tracker of consumed letters has no access to that binding.

Target agreement alone gives no source syntax equality or new `ExactTree` proof. The transport above avoids requiring one. Agreement on recognition alone would not preserve the selected split. If changing the outer policy too, `LanguageWitnesses.marked_eq` in the supplied `PolicyTest.lean` characterizes the additional condition after identifying the inner trie. The two folded tags must agree on all successful words up to the depth. It imposes no check on rejected-word transitions, hence the separate reset proof. The two substitution orders here use the general library theorems directly in the explanation. The new checked application specializes the repeated binding and a nested instance.

## Work log

I received the project baseline, public protocol and request, frozen tooling at 56403bbb, precompiled dependencies and shell instructions. The session included coordination history about other repository work. I had no prior view of a solution, the setter's private materials or another submission. I used the supplied files, repository guidance, dependencies, project compiler and Lean diagnostics. No outside help, new host library, separate hand-written Lean check, tool edit or shared build was needed.

I first ran the original entry on the visible request. Its resumed tag fails the new expectation with identical inner factors (`baseline.out`). I reused the entry template, changed the three imports and entry name, and used two explicit Init library links in the new policy. The first pulse run passed (`pulse.out`). The printout and inspection passed (`check.log`, `inspect.log`). I then checked one resumed case, extended the cases, checked local replacement at one depth, extended it to the full result, and checked the nested witness. The final checks are in `cases.log` and `nested.log`. Extra runs are in `limits.out` and `again.out`. No failed implementation attempts. The only warning was the existing unused binder in generated Pattern. The tool prints axiom dependencies including propext and Quot.sound for the law and also Classical.choice for the packaged entry. These local checks do not constitute an independent exhaustive audit.

All definitions and proofs are in author files. The optional case and replacement projects import the entry without affecting its execution. Lean still supplies the standard operations, indexed laws, adapter, elaboration and kernel checking. The author must know those declaration paths and argument orders. I left the original baseline files unchanged.

Elapsed time was approximately six minutes, including guidance, checks and this report (about 13:56 to 14:02 UTC on the workspace clock).
