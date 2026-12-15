# Adding cut to the project

**Keep the small interface for finite binding operations.** The earlier structural proof worked without modification for two different local scopes on the same operation. The change exposes a maintenance cost in the author's closed Boolean tag type. Naming the tags before writing constructors and laws would have avoided most of the mechanical edits. I would make that change in author guidance and offer the explicit induction lemma from the first assessment. This result does not justify new syntax or a primitive cut.

The initial hashes all checked before starting. The original report.md remains unchanged, with a copy of its sources and evidence in before/. The request hash for change.md is 363718e36c2f16eccbdeeb6ece2a5194aa501be2e7fa9081e6b1d7be3168be85. I received only the change and the instruction to continue. No other author results, setter tests or extra assistance were used.

## What changed

Peel.forms lines 68–100 use Option Bool for the operation tags. The previous tags sit under some. The new tag none has child depths 2, 0, 1 in storage order success, subject, failure. The public cut constructor takes a subject in V, a failure branch in Fin 1 ⊕ V and a success branch in Fin 2 ⊕ V. On failure, slot 0 is the entire input word. On success, slots 0 and 1 are the prefix and suffix. Both branches see the old variables in the right summand. No branch extends the other.

The specification uses takeWhile and dropWhile with Boolean negation, then strips the first bit of the nonempty remainder. This drops exactly the first one. The executable forces the subject builder with an empty suffix, calls List.span, passes only the appropriate bindings to the selected branch and returns its builder. See lines 112–138. The list specification is pure and mentions the subject value three times. The executable passes the value once to divide. No runtime sharing claim follows from the proof.

The key additional obligation is divide_ok at lines 190–194. It transports List.span_eq_takeWhile_dropWhile through the chosen branch and final suffix. The preceding parts_ok proves the claim for arbitrary parts by cases on the remainder, using the earlier encode_env at both bound arities. Then cut_ok uses the existing decode on the subject. The same open theorem covers all terms built with any mixture of the three operations and arbitrary related environments. The old terms, first entry and first downstream tests are unchanged. The new entry uses correct and cut_chosen. The latter reduces in the list algebra against the formula cutAnswer, without reducing the executable on symbolic inputs.

The second entry's full name is Projects.P_Peel.entry_slice. File cut-names gives its five declarations in constructor order, Projects.P_Peel.user_sliceExecute, Projects.P_Peel.user_sliceExpected, Projects.P_Peel.user_slice_checked, Starter.parsePair and Starter.display. File names still checks entry_go. In audit/Cut.lean the downstream consumer separately implements the request by recursively accumulating zeroes until the first one, without span, takeWhile or dropWhile in scan. The induction in formula_agrees proves this reading for every accumulator and word. The installed_spec equivalence and actual entry proof imply the result for every pair. The selected, reader and writer theorems also check the three projections directly.

## Edit and proof costs

| Measure | Initial | Extended |
|---|---:|---:|
| Project lines including imports | 229 | 318 |
| Library references | 68 | 80 |
| Distinct library names | 54 | 66 |
| Project definitions | 50 | 72 |
| Project proofs | 17 | 23 |
| Entries | 1 | 2 |
| Additional ordinary Lean providers | 0 | 0 |

Only Peel.forms changed among the project sources, with 114 added and 25 deleted lines. Of the earlier declarations, 35 definitions, 12 proofs and the first entry remain textually unchanged. Four more proofs only change a tag or tag type in their parameters. The fifth revised proof dispatches between cut_ok and the original Boolean cases, now called original_ok. No declaration was removed. Elim.forms, the inductive argument, suffix relation, environment extension, selected peel program and first entry proof all carried over. The 12 new imports are ordinary Lean declarations reached via the same Starter. No additional repository dependency was needed. The downstream audit adds two definitions and six theorems, independent of the project build. Counts come from change-count.py and change.diff, with details in costs.log. These are source costs. I did not measure execution speed or memory.

The important limitation is that changing the signature changes the raw type. Callers using the public constructors can keep their term source. Direct clients of the old Boolean tag encoding would need edits. I did not prove a translation on stored terms from an old compiled module. A useful next check would preserve old raw terms across a signature embedding and prove agreement after mapping every child, comparing that cost with re-elaborating unchanged constructor clients.

## Reproduction and negative tests

From the repository root run

```sh
d="$PWD/.git/conaled/tasks/1149-smaller/project-work"
bash "$d/replay.sh"
bash "$d/audit.sh"
LEAN_PATH="$d" direnv exec . python3 scripts/forms-project.py run "$d/Peel.forms" slice 01 10
```

Under change-attempts, red.log shows the missing entry before implementation. Inspect.lean and inspect.log record declaration discovery, including two incorrect lemma guesses. Snapshot a checked the general extension and old entry on the first attempt. Snapshot b added the cut program and proof and also checked on the first attempt. The earlier explicit-motive technique worked for the new dependent case analysis. Three deliberately changed projects failed check with exit 1.

* pred replaced the executable span predicate with identity. The failure appeared in divide_ok.
* scope passed the two-variable success branch as the failure branch. The term was rejected at construction because the scopes differ.
* select returned y instead of x in the final position. The term typed correctly but failed cut_chosen.

Both final scripts exited 0. See change-replay.log and change-audit.log. The original six CLI cases passed without editing test.sh. Both five-name inspections passed. All new CLI cases follow.

| x | y | slice |
|---|---|---|
| 01 | 10 | 00101 |
| 0 | 00 | 0000 |
| 1 | - | - |
| - | 1 | 1 |
| 0 | 01 | 0001 |
| 1 | 101 | 0111 |
| - | - | - |

The boundary cases include no delimiter, an empty word, either endpoint and further ones in the suffix. The entry proof reports propext. The installed record and downstream proofs use at most propext, Classical.choice and Quot.sound. The original 16 repository inputs, tools and toolchain still match the pinned base. These focused checks do not certify runtime code generation or exhaustively audit generated auxiliary declarations.
