# Cut at the first one

Keep the initial library for this second operation. It supported a different context in each branch and an author-defined search without an extra import, change to the fold or change to the substitution proof. The main cost was proving the search and the new semantics. The author also still handles finite positional arguments and the proof that lifting an unbound child leaves evaluation unchanged.

## Contract and reuse

The independent rule is a decomposition. In Peel.lean, Gives.miss requires no true member and binds the full subject in slot zero. Gives.hit requires a subject of the form `l ++ true :: r` with no true member in l. It binds l then r, leaving r unrestricted. Each rule evaluates only its own branch under an extension of the parent valuation. Scope sizes are 0, 1 and 2 for subject, failure and success. Neither extension embeds the other. This is a claim about scoped syntax and resulting values. There is no claim about time, sharing or how often a compiler forces a child.

The executable firstOne scans through false bits and stops at the first true bit. firstOne_none, firstOne_sound and firstOne_append prove the two directions needed for a miss and a hit. They appear before the signature, independent of the expression machinery. Gives.sound uses the absence and prefix hypotheses to identify the computed branch. complete uses the search result to reconstruct a derivation. Their existing cases survived. agreement, gives_subst and the first entry proofs are unchanged text and rechecked on the extended signature. The old source now inhabits the extended grammar. This demonstrates source reuse without a separate embedding theorem for all terms of a frozen previous grammar.

cutSelected at line 300 uses cat, cut and peel. cutExpected (316) independently specifies the two cases for every pair and every legal first split, without calling firstOne or eval. The conditions cover all inputs by firstOne_none and firstOne_sound. cutExpected_unique (322) proves uniqueness for any two satisfying outputs. cutSelected_meaning (333) uses agreement, the constructor equations and the search laws to characterize Gives by this relation in both directions. cutChecked derives existence for the actual execution via complete. cutInstalled (355) checks all proposed outputs against both the actual fields and the independent relation. cutObserved (362) connects the specified word to display after a successful supplied parse.

## Evidence and effort

The original result hashes verified before editing. report.md and all original checks, runners, scripts and selection are unchanged. attempts/change/base.txt preserves the starting Peel.lean. The diff in attempts/change/peel.diff contains 175 inserted and 3 removed lines (195 to 367). Two removals update signature clauses, the third moves the closing namespace. The net 172 lines include 42 for the search and its laws, 44 for extending the signature, rules, execution and induction proofs, and 86 for the constructor, equation, selected term and installation. Additional files are CutChecks.lean (45 lines), CutRunner.lean (3), cut-selection (6), cut-test.sh (12) and change-replay.sh (11). These are source counts on a single attempt series, with neither runtime benchmarks nor a paired productivity comparison.

The first CLI test failed as intended with the old entry selected (01101 instead of 00101). Under attempts/change, 01 checked the search laws and 02 the whole extended agreement. 03 had an extra tactic after erw closed the goal and a missing parenthesis on the source. 04 repaired those and passed. 05 strengthened the selected proof to an iff and added uniqueness and installation. 06 removed redundant namespace boundaries. check1 passed with a constructor-shadowing warning corrected before the final replay. No additional assistance or prior exposure beyond the sealed report, my initial work and change.md. No budget overrides or new imports.

From the repository root run

```sh
D="$PWD/.git/conaled/tasks/1149-smaller/ordinary-work"
bash "$D/change-replay.sh"
direnv exec . lake env bash -c 'cd "$1" && export LEAN_PATH="$PWD:$LEAN_PATH" && lean -j1 -EhasSorry --run CutRunner.lean 01 10' _ "$D"
```

change-replay.log records both entry inspections, six old and six new successful runs, theorem types and selected axiom reports. The new selection was Peel.cutEntry with Peel.cutExecute, Peel.cutExpected, Peel.cutChecked, Starter.parsePair and Starter.display. Check cases include repeated delimiters (01 10 gives 00101), no delimiter (0 00 gives 0000), leading delimiter (1 110 gives 1011), final delimiter (0 01 gives 0001), first delimiter inside y (0 1010 gives 10000), and two empty inputs. CutChecks.reject_second proves the later cut's 01011 fails the actual spec on 01 10. CutChecks.arbitrary_replacement proves the selected claim survives any substitution of open terms for x and y.

The independent first-prefix condition is essential. Dropping it permits a later split in a rule and can force contradictory answers if every split is required by a spec. Retain this negative check when testing new presentations. If repeated proof bookkeeping matters, test a supplied simplification law for evaluation beneath a zero-slot extension. That would spare the raw lift derivation while leaving the domain search, first-prefix obligation and installation visible. No evidence here distinguishes a library shortcut from new surface support in general. Existing trust limits apply to command execution, dependency artifacts and selected axiom checks. No integrated audit or external review is claimed.
