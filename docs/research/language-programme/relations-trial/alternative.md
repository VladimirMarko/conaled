# Alternative assessment for #928

Keep explicit matrices as a direct author option and a finite target for other presentations. Keep the general comparison at `FiniteTheory.Link`. Try overlapping labels for authors who explain allowed pairs by common observations. Hold off on a second supported grammar until a checked source bridge and an independent editing trial justify it.

## A different way to author the same relation

Give each value a finite set of local labels. A pair is allowed exactly when the sets intersect. On paper, equality of one label per value cannot express the example’s blur even allowing different label functions on each side. Both bit values meet tone 1, forcing equal labels, yet only bit 0 meets tone 0. Overlapping sets solve that problem. The earlier common-label facility has additional restrictions on size and named observation (docs/research/language-programme/theory-files.md, steps 1 and 4).

I used the frozen paths.relations models, routes and program with the following replacement for the four direct grids. Each word gives one set of characters, in value order. A slash divides the carriers. A dash denotes the empty set.

    blur    a b   / a ab b
    split   a b c / a b b c
    direct  a b   / a ab ab b
    strict  a b   / a ab a b

Expand each line to the corresponding relate entries by listing 1 for nonempty intersection and 0 otherwise, looping over left words outside and right words inside. Leave `via path blur split` intact. The expansion reproduced the example byte for byte. Removing b from shade 2 on direct alone changes precisely the pair (1,2). In Python I also reconstructed all 64 binary 2 × 3 matrices, assigning a fresh label to each 1 and placing it only at that cell's endpoints. This works on paper for any finite matrix with enough distinct labels, since sharing a fresh label requires exactly those endpoints. The scratch syntax uses single characters and the general statement has no Lean proof here.

## Executed checks

All nine files changed from a338ba51 in the checkout matched the frozen 2eacccae66a6988bf46b106c980615235dcc7e36 blobs. Quick checks passed. In the project shell at repository root, for each row run the following with the expanded file and indicated arguments, using prebuilt modules.

    lake env lean --run scripts/Relations.lean "$file" "$mode" "$route" negative 0 0 "$y" 1 > "$out/Proof.lean"
    lake env lean -EhasSorry "$out/Proof.lean"

| File | Mode | Route | y | Replayed claim |
|---|---|---|---|---|
| original | emit | path | 1 | success 1 2 |
| original | missing | path | 0 | blocked |
| original | missing | path | 3 | absent |
| original | emit | direct | 0 | success 1 2 |
| original | emit | direct | 1 | success 1 2 |
| changed | refute | direct | 1 | counter 1 2 |

All six passed. At y = 0 only tone state 0 connects the states and its limit is zero. Direct has exactly the same endpoint relation as the composite by inspection, yet accepts that run. Preserve the route and limits through expansion. Shared labels are reasons for pairing individual values, never substitutes for a legal middle input. For path at y = 1 diagnostics show tone input (1,1), result 1 and failed universal transport from bit to tone. The latter is independent of the successful open-term preservation and legal run. See Examples/TheoryRelations.lean lines 29–46, 80–96 and 118 onward, Examples/RelationReplay.lean lines 30–52 and scripts/Relations.lean functions laws and command. Transport diagnostics are comments outside Verified.

## Trade-offs and next test

The strongest reason to keep matrices is that their exact extensional declaration is already replayable, including arbitrary exclusions and empty rows without inventing names. Examples/RelationSource.lean lines 23–41 validate dimensions, bits and route matching. Examples/FiniteTheory.lean lines 76–141 prove preservation over arbitrary relations. No new preservation primitive is needed for any labeling.

The trial setup was one small Python expander, a dictionary of rules and replay commands. Recurring work here was 24 sets with 28 memberships plus separators versus 34 bits across four edges. Those counts measure neither time nor readability. A shared label describes a whole rectangle, useful for groups but risky for an isolated edit. The fresh-label construction costs two memberships per allowed cell plus label management. Expansion still materializes the full grid and leaves the same search. A single edited membership can change many pairs.

Changing blur to `ac b / ac abc b` also reproduced the original file byte for byte. The pair (0,0) then shares two labels instead of one. Expansion forgets names and multiplicity. Current replay verifies only the expanded source (Examples/RelationReplay.lean lines 74–94). It cannot detect a buggy expansion or establish which explanation survived an operation. This is a limitation of the alternative, consistent with the current extensional goal.

Smallest next step for a trial is a checked finite expansion from the original label lists with pointwise equivalence between grid lookup and nonempty intersection, retaining authored text and the two separate edges in replay. Test duplicate explanations, empty sets, malformed dimensions, a shared-label edit affecting a rectangle and the six cases above. Show the resulting pair changes to authors. Compare editing a grouped observation and a lone exception on unseen tasks before choosing defaults. Witness-sensitive preservation would need a separate contract if requested.

I saw the shared brief, repository guidance, candidate and earlier labels documentation, with no previous role in this trial or exposure to other findings. One isolated experiment, no shared build, audit, external technical assumptions or general productivity claim. Scratch evidence beside this report includes expand.py, run.sh, control.sh, both logs, expansions and six proof files. No failed replays.
