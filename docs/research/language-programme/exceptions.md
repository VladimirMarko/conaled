# Excluding one pair while keeping its reasons

Studio 1 and display 3 share both shifts. Suppose a schedule needs to
block that comparison for one review. Editing either shift changes
what the schedule says. In the experimental `witness` command an author
can keep both assignments, exclude the pair and verify a specific
reason that would otherwise permit it. Use a [matrix](relations.md)
when only the cells matter. Use [groups](overlap.md) when editing the
shifts themselves. The experiment adds no default exclusion policy.

## Try the edit

The [studio assignments](../../../experiments/theory-files/studio.groups)
and [matrix](../../../experiments/theory-files/studio.relations) reproduce
the Add stage of the [independent trial](overlap-trial/author.md).
[One extra line](../../../experiments/theory-files/except.groups),
`veto feed 1 3`, produces the [one-bit edit](../../../experiments/theory-files/except.relations)
specified by the trial author. Delete that line to restore the original
file exactly.

```bash
lake build Examples.OverlapSwitch Examples.ScriptReplay
d=experiments/theory-files
out=$(mktemp -d)
overlap() { lake env lean --run scripts/Overlap.lean "$@"; }
overlap "$d/except.groups" witness "$d/except.relations" feed 1 3 day suppressed \
  feed clear 1 1 3 3 absent > "$out/BlockedPair.lean"
overlap "$d/studio.groups" witness "$d/studio.relations" feed 1 3 night allowed \
  feed clear 1 1 3 3 success 0 0 > "$out/Restored.lean"
lake env lean -EhasSorry "$out/BlockedPair.lean"
lake env lean -EhasSorry "$out/Restored.lean"
python3 scripts/test-overlap.py
```

After the matrix path give an edge, two zero-based positions, a shared
label and its status. Both statuses require the label at **both** ends.
`suppressed` requires a veto on that pair. `allowed` requires that the
pair remains permitted. Both day and night work before and after, with
the appropriate status. An invented shift fails. A veto on the already
absent pair (0,4) leaves the entire matrix unchanged. It cannot create a
shared label. The optional header goes first and names the observed
group edge. Values outside the carriers, a second header and a mismatch
with the supplied matrix all fail.

Then specify route, program, left state and choice, right state and
choice and the [expected outcome](overlap.md). These inputs can examine
a different pair, or a longer route. The two checks share a matrix.
They do not prove that the observation caused the outcome or that the
route used that particular reason.

[Evidence.permission](../../../Examples/OverlapEdit.lean) gives the
effective relation at the requested position of the resolved direct
edge. The [replay tests](../../../scripts/test-overlap.py) extract denial
at (1,3) and permission at (2,3), the latter from a program run with
state (1,4) and choice (2,1). The proof checks the original groups against their carriers,
replaces the selected row in the expansion, checks the resulting rows
against the second file and resolves the edited edge again.
`Edit.cell` proves permission at every pair iff a shared label exists
and the veto misses it. `Edit.undo_cell` recovers the original
criterion. The second field uses the existing
[program claims](../../../Examples/RelationReplay.lean). A successful
claim still requires the operation laws, ranges and legal inputs.
Absence alone establishes no preservation law.

## What an operation does to a reason

Use the [paths example](../../../experiments/theory-files/paths.groups)
and change only the first group row to

```text
groups blur bit tone a:h b:c / a:h a:c b
```

The matrix and reflection law survive. Both (0,0) and (0,1) have
reason `a`. Reflection sends them to (1,2) and (1,1), whose only reasons
are respectively `b` and `c`. Thus a function of the old label alone
cannot supply a correct new label. With both endpoints available,
existence of an output reason for every input reason is equivalent to
preservation of the relation. [Both proofs](../../../Examples/OverlapSwitch.lean)
concern underlying memberships. Neither specifies a preferred proof
when several reasons work.

Now prepend `veto blur 0 0` and clear the first bit of the blur row in
the matrix. The [composed tests](../../../scripts/test-overlap.py)
observe two independent effects on `path negative`.

* Inputs `1 1 3 3` still admit a legal middle value, 2. The outputs
  (0,0) are now unrelated. The former success becomes `counter 0 0`,
  refuting preservation. A stale success claim fails.
* Inputs `0 0 0 1` originally had related endpoints, but the only
  middle state was 0, with no legal choice. Removing the first pair
  makes the state comparison absent. Checking a shared label cannot
  replace a [legal middle witness](traces.md).

## Edit and proof cost

These are generated UTF-8 source bytes including the final newline,
with the paths inside `include_str` replaced by empty strings for
counting only. Replay uses the real files. All three requests ask for
absence on `feed clear 1 1 3 3`.

| Input | Edit from Add | Bytes | Evidence retained |
|---|---|---:|---|
| Matrix, `missing` | One bit | 721 | Effective outcome |
| Shorter repair from the author trial, `expect` | Three membership words | 1181 | New memberships and outcome |
| Exclusion, `witness` | One four-word header | 1849 | Original memberships, suppressed day label, effective outcome |

The shorter repair makes display 3 its own group, losing day at (0,3)
and night at (2,3). The header leaves both intact. Both group commands
also need the matching matrix as a check. The new command uses
[`Script.from_lines`](../../../Examples/ScriptReplay.lean) for each file,
including the lines in addition to the token rows. This contributes to
the size difference. The counts compare emitted files, not minimal
proof terms or author time. A rename that keeps the same grid invalidates
the old source proof. These small examples give no evidence for a
general exception language or a policy for reconciling competing edits.
