# A new packet introduction

Retain `Program` for independently checked quotations. Give an extension a fresh branch whose dispatch the host controls. Require the quotation to commute with substitution if clients inspect the target tree. The frozen interface alone guarantees neither that law for a family of programs nor preservation of an existing source operation.

## Checked evidence

In `Trial.lean`, `lastChoice` chooses `Fin.last (n + 2)` at index `k = n + 1`. The local implementation (lines 9–15) supplies this meaning, a typed quotation of `let k = succ e in (k, succ k)`, and a comparison by reduction. `lastPacket_target` pins the tree. `copy_fails` proves for every expression and environment that copying the index instead misses the selected element, even though it fits the bound.

- **Shared proof.** `execute_last` specializes `Program.execute` to the two explicit numbers with any stack tail. `Program.replay` recovers the dependent packet. Without the record, `execute_direct` also needs only `StackMachine.compile_correct` and reduction for the same stack equation. The benefit here is packaging the comparison for reuse, including recovery. Neither approach rebuilds the compiler proof.
- **Local law.** `eq_of_target_eq` derives equality of programs from target equality using both comparisons, `LanguagePacket.recover_fields` and `Program.ext`. Thus `lastPacket_reindex` needs only a definitional equality of target trees for arbitrary simultaneous substitutions. This shortcut depends on recovering the selected packet from its fields. `inlineNonvar` keeps precisely the same meaning but inlines the let for nonvariables. Substituting `succ x` for `x` leaves a let on one route and a pair on the other (`inline_meaning`, `inline_fails`).
- **Host obligation.** `Intro` distinguishes two constructors. `extend` fixes the old branch by definition for every new rule. `extend_reindex` combines `standard_reindex` with the new target law. Fresh names alone are insufficient. `overwrite` uses both constructors, executes correctly for its own meaning and commutes with substitution, yet `overwrite_fails` separates its host branch from every `extend` given any input and environment. At input 4 after substituting `succ x`, the fresh, host and overwritten host branches executed to (6,7), (6,6) and (6,7).

This is a two-branch wrapper over a frozen expression language. The host still supplies dispatch and source substitution. No general composition of independently added syntax was tested. Next, combine two fresh rules in both orders and check preservation of each earlier quotation and its substitution law without editing the earlier cases.

## Trial record

Independent assignment under `docs/research/language-programme/challenge/brief.md`. Exposure included the requested operation and controls, repository guidance, shared Lean sources and unrelated coordination messages. No other trial drafts or integration source were consulted. Agent configuration and resource measurements unavailable. No Lean resource overrides. Base `fed4862f82999882a9db396c7f92007b1d25ad37`, Lean 4.35.0, `Examples/OpenPacket.lean` SHA-256 `02f443b82f0cf1be5def0585433e12e5b58d9cf1caa935f2efb1c11e7495a727`.

From the repository root, feed `Trial.lean` to `direnv exec . lake env lean -EhasSorry --stdin`. All three incremental checks passed. Appending `logs-probe.input` separately checked execution, signatures and named theorem axioms (only `propext` and `Quot.sound` occurred). Appending `logs-negative.input` instead failed as intended when proving host preservation by reduction. The inequality proof above establishes actual incompatibility. Logs are alongside these inputs. These probes used existing imports and did not run integrated acceptance.
