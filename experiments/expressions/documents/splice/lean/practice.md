# Direct Lean practice for #988

On 2026-12-14 the first recorded time during setup was 13:34:21 UTC.
I read the shared brief, repository guidance, the three required workflow
and edit reports, both published source routes and selected client proofs.
I had inherited general repository instructions and unrelated coordination
messages. I had no prior involvement in this example, no access to the
change, other attempts or reference answers and no help beyond the brief,
provided checker and published baseline. No unexpected exposure occurred.

The checkout and all three inputs matched commit
`414c2f899b238a3c910224db5aa8e1f6cad5ba9f`. I compared the inputs and
saved practice copies byte for byte to the files under
`experiments/expressions/documents/rows`. In the repository shell
(`direnv exec . bash`), I ran `lake env bash "$work/check" lean "$work" practice`
with the assigned absolute directory. From 13:34:46 to 13:34:48 UTC
the checker compiled Edits, Rows and Stack with Lean 4.35.0,
`-EhasSorry -j1`. All three logs were empty. No changes, retries or other
compilations. Client inspection continued through 13:34:53 UTC.
The external replay, controls and audit are outside this practice check.

## Worked example

In `Edits.lean`, `run` uses `act snoc` on pairs of words. In `Rows.lean`,
`plan` uses `act addBit` on the identity rows `start`. Each row keeps its
input field and appends bits to a literal suffix. `lookup d` reads the
selected word from d and appends that suffix. Associativity shows it
preserves appending one bit. `simulate` lifts this law through every edit
by induction on the tree for an arbitrary initial pair. Sequencing applies
the second hypothesis at the updated pair. Scope keeps the original
heading and uses the body projection of the induction hypothesis. As
`decode start d = d`, specialization gives `correct`.

`trial` copies the temporarily extended heading to the body, restores the
heading, then appends 0 to the body. Its rows select the heading twice,
with suffixes [] and [1,0]. For any words h and b, `trial_result` gives
(h, h ++ [1,0]). `Stack.lean` projects the origins, emits each suffix
bit via `WordCode.emit` and pairs the typed terms. `end_to_end` combines
`correct`, `lower_eq` and stack compiler correctness through `execute_eq`.
Thus `execute (plan trial) d z` returns the stated result and unchanged
typed tail z.

To run the published example, use the Bash replay in
`docs/research/language-programme/document-rows.md` from the development
shell. `Demo.lean` evaluates `withTail (plan trial) marker [true]` and
the expected output is `(([false], [false,true,false]), [true], ())`.
I inspected these clients without running them. `Controls.lean` shows
why a single concrete run can mislead. Copying the body instead gives
the same answer on ([], [1]) but a different result on ([], []).
