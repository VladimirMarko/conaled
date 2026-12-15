# Independent extension assessment for #1149

## Result and recommendation

Both entries passed. Keep the small starter and the direct datatype route. The same all-suffix invariant handled a second operation whose branches introduce different variables. The optional bridge again earned its cost when using the library substitution law. The strongest reason to add a helper is repeated work proving that old variables and numbered slots realize the same extended valuation. A library lemma or worked example on extending a valuation relation would target that cost. This change gave no evidence that cut or a general context-changing fold must be a core operation.

For requests specifying an actual source term, inspect the selected syntax in addition to proving its result. On every pair with no delimiter in x followed by y, both x and the whole subject are strings of zeros. Concatenating them in reverse order is unobservable. CutControls.distinct proves two sources unequal, and CutControls.indistinguishable proves they agree on all pairs, including the success cases. The required source in Alternative.cutSource places the subject first. The proof does not license reversing concatenation in general. CutOpen.separate checks a second use with subject y, x equal to 1 and y equal to 0. Both orders use an accessible outer variable and a fresh failure binding. They yield 01 and 10. This distinguishes the two local rules where no input to the installed entry could.

## Edits and proof reuse

Counts include blanks and test statements. The adjacent .diff files compare the four edited files with initial-copy. The initial report is untouched.

| File | Added / removed lines | Work |
|---|---:|---|
| Split.lean | 51 / 0 | Domain operation, accumulator scanner, proofs and specialization |
| Alternative.lean | 93 / 1 | Import, 33 extra lines before the new client, 59 for the new term, formula, entry and proofs |
| Bridge.lean | 52 / 3 | Optional translation, operation semantics, preservation case and substitution example |
| Alt.forms | 5 / 0 | Three imported names, one proof application and one entry |
| replay | 1 / 0 | Compile the local Split module before Alternative |
| CutControls.lean and CutOpen.lean | 89 / 0 | Extra syntax and observational controls |
| RunCut.lean | 2 / 0 | Direct CLI driver |

The direct constructor takes a subject in V, a failure branch in Unit ⊕ V and a success branch in Side ⊕ V. Side has before and after cases. The two disjoint extensions preserve all earlier variables and exclude each other's fresh slots. The existing meaning, emitter and proof by induction each gained one case. Their previous cases, agreement, original source, installed formula, proofs and controls remain unchanged. The term type itself changed, so external exhaustive matches would also need a case. This is source-level extension with rechecking, without binary compatibility claims.

The structural split builds the prefix on return from recursive calls. The scanner accumulates zeros and reverses them once on success. scan_eq covers arbitrary words and accumulators. The cut proof uses scan_nil with the existing open-term hypothesis on the subject. Both branches preserve the prefix law on their new variables and inherit it on earlier variables. The external cut_failure and cut_success consequences characterize the installed output when the whole word contains no one, or for any decomposition whose prefix contains no one and whose next bit is one. The suffix is completely unrestricted. These claims use split_none and split_first independently of the scanner. The selected proof composes open-term agreement with cut_selected rather than specializing the executable calculation.

The bridge uses binder counts 0, 1 and 2. Its preservation induction gained a case, while subst_meaning, the original swap proof and the shared substitution theorem needed no edits. cut_swap checks substitution on the new nested term. Reusing the initial Fin and valuation repairs was sufficient. The forms route again installs external Lean definitions and merely applies their correctness proof. It does not measure writing this language and scanner inside forms.

## Replay, attempts and limits

From the repository root with the supplied dependencies available, run

```sh
D=.git/conaled/tasks/1149-smaller/alternative-work
bash "$D/change-replay" "$D"
direnv exec . lake env bash -c 'cd "$1"; export LEAN_PATH="$PWD:$LEAN_PATH"; lean -j1 -EhasSorry CutOpen.lean' _ "$D"
```

The first command after the assignment rechecks both direct entries and both project selections using names, project-names, cut-names and cut-project-names. change-replay.log and change-status record exit zero, six direct cases per entry and one project execution per entry. New direct cases include 01 and 10 yielding 00101, 0 and 00 yielding 0000, an empty x with terminal delimiter in 001 yielding 00001, and 1 and 011 yielding 1101. Both empty arguments, and the subject consisting only of a delimiter with empty y, display the empty result. The separate final check is saved as open1.log.

change-attempts.md gives the chronology, including reuse of the earlier elaboration repairs. I verified the original seal before editing. The allowed environment, prior exposure and validation limits remain as in the initial report. Only change.md was added to my brief. No new host or project facilities, assistance, hidden examples or other submissions were used. Costs here are source and proof changes. I did not measure runtime, compare agent productivity, perform exhaustive declaration auditing or prove every future extension supports the same invariant.
