# Library lending as a file author

**Keep this finite experiment for another iteration.** I could add a binary resolution policy, two meanings, two observations, a selection and a substitution without touching Lean. The strongest result was replay of both supply certificates and an exact-edition refutation from my first file. Keep the typed substitution, comparison and compilation laws reusable. Leave numeric labels, tables and the fixed two-input selection protocol in the finite application. I chose the partition and operation meanings. The form of the preservation judgment itself was fixed.

## First attempt

I read the brief, guidance, signals, file guide and script before recording [intent](../../../../experiments/theory-files/intent.md), then inspected replay and wrote [extension.theory](../../../../experiments/theory-files/extension.theory). No edits or retries were needed. The first failed command was the intended exact comparison (stderr). It identified resolve as the failing law and showed two legal results. No unexpected obstacle arose on the original task.

Zero means none, 1 paperback and 2 hardback. The borrower policy takes the first available edition, the library the last. The program offers the request and the opposite of the usual edition (none stays none). When the library has no stock only 0 is legal as input and answer. Both other states allow all three choices.

| Query | Borrower | Library |
|---|---|---|
| loan 1 1 | 1 | 2 |
| swapped 1 1 | 1 | 2 |
| loan 1 0 | 2 | 2 |
| swapped 1 0 | 1 | 1 |
| loan 0 1 | rejected | untested |
| loan 0 0 | untested | 0 in Fin 1 |

These are samples. In the swapped body a free x replaces v beneath a let binding x. Capture would give 2 twice at (1,1). At (1,0) the swapped expression is legal even though feeding (0,1) to the original command fails. The parser constructs a new term with simultaneous substitution (Examples/TheorySource.lean, body and add). Examples/FiniteTheory.lean proves run_substitute for total meanings. This supplies no preservation of input admission. The new selection was checked against the original limits.

Positive and Swapped each certify preservation of supply for every Program in this vocabulary on label-related inputs, plus both endpoint range checks and agreement for the named term on every legal common input. See Preserves and Laws.preserves in Examples/FiniteTheory.lean and Query.guarantee in Examples/TheoryReplay.lean. Negative checks the legal distinguishing run (1,1) yielding (1,2) via refute_at to prove failure of the exact certificate. A request for refutation at (1,0) failed as expected. The meaning of the table entries as library policy remains my responsibility.

## First diagnostic obstacle

After the original checks I narrowed just the second bound to 2 in a separate control. Both local laws pass. At (2,0) the comparison reports two failed global range checks and matching answers 1 and 1. It gives no failing input. At (1,1) it prints 1 ~ 2 even though only the first sample result is legal. Running the library policy reveals the illegal 2, and refutation correctly refuses this pair. Both compares exit 1. This is a diagnostic limitation. I found no false certificate.

First change scripts/Theory.lean report and compareAt to show sample legality per endpoint and a failing legal input, answer and bound for each failed Closed check. Test that (1,0) explains failure at both endpoints even when sampling (2,0). Keep the existing law and replay conditions. A checked rejection from failed closure would be a separate useful addition.

## Cost, exposure and reproduction

I entered 24 operation cells, including duplicated other rows. Binary Law quantifies over four carrier values, so a full traversal can consider N⁴ tuples. Test larger carriers before extrapolating. Try another author with independently chosen observations that require different endpoint encodings. The present shared label vector cannot directly express different decoders. This trial gives no reason to impose that restriction on a general core.

Base 75473bc8, snapshot 236a2e73. I compared the seven named checkout files with snapshot bytes. Lean 4.35.0, prebuilt modules, no rebuild or integrated audit. I had the shared brief and existing examples, no other assessments or assistance with this file. Configuration, token attribution and complete independence are unverified. No productivity comparison.

Run in the project shell at the root with Examples.TheoryAdmission built.
The original timing samples include shell setup. Each CLI call took
roughly 1.6–1.7 seconds and separate replays 6.7–6.8 seconds, one run
each with default Lean budgets. Each process had a 45 second limit.
Regenerate after moving the source.

```bash
D=$(mktemp -d)
file=experiments/theory-files/extension.theory
check_loan() { lake env lean --run scripts/Theory.lean "$file" "$@"; }
check_loan emit supply loan > "$D/Positive.lean"
check_loan emit supply swapped > "$D/Swapped.lean"
check_loan refute format loan 1 1 > "$D/Negative.lean"
for proof in Positive Swapped Negative; do
  lake env lean -EhasSorry "$D/$proof.lean"
done
```
