# Who may install a journal draft?

Two [old journals](narrow-journal.md) both have revision 1. One
contains a zero at key 0. The other contains 127 at key 1.
Applying the old same-branch installation procedure across those
branches drops 127. It checks the phase and revision, which agree
on these two journals. The procedure requires the caller to ensure
that both roots belong to the same history.

## Two admission rules

Bind each [ticket](../../Applications/Durability/NarrowOwner.lean)
to the identity of the branch selected at capture. It carries that
identity, the captured revision and the staged frame. Capture succeeds
only for an eligible old journal. At publication compare against the
currently selected root and install atomically. A mismatch returns
`stale` immediately, including for a proposed interruption before
selection. On a match use the existing switch windows.

* `full` decodes the staged frame, reconstructs the entire expected
  old root and checks equality, including branch identity. Exact
  round trip lets us omit a second copy of the old journal. This
  works even if the current root came from an unrelated history.
* `quick` compares branch identity, phase and revision. It does
  no row comparison. The staged bytes are still needed for installation.
  This saves decoding and comparing up to the full list at publication.
  The journal here allows only two keys. The comparison counts fields,
  with no constant time claim for unbounded identifiers or revisions.

Both rules assume an intact ticket produced by capture, a trusted
current selector and serialized comparison and installation. A ticket
is data, with no proof of origin against forgery. The selector must
supply the actual current root. Passing a readable archived root as
current would defeat that condition.

## The extra condition on a short comparison

`Later` requires a root with the captured identity to descend from
the capture by ordinary journal commands. Different identities
need no relation. Each command leaves the state unchanged or strictly
increases its revision, including a switch with a competing write.
Consequently equal revisions along that history imply equal states.
Successful recovery determines a unique canonical disk. Together
these facts give `quick_iff`. For a genuine capture the two procedures
then return identical replies and disks at every switch cut.

`continuation` takes either exact comparison and a recoverable current
disk. On admission the reference machine attempts the switch from
the current integer state. The cut determines whether it takes effect. A rejected attempt
leaves that state in charge. The proof gives the same reply and
recovery, followed by agreement on arbitrary finite command lists,
including submissions, retries and further switches, and every final
keyed read.

## Fork and restore

Use one external allocator for every branch that can exchange drafts.
It durably reserves an unused natural number before selecting any
fork or restored root. Its high water mark survives rollback of the
journal and never wraps. Publishing after restart on the same branch
requires continuity of that branch's history. A restore from an old
image always gets a fresh identity, even for identical contents.
The model assumes this allocation and selector discipline. It proves
in `revoked` that issuing an identity above a captured one makes both
guards reject the old ticket for every disk and cut, and advances the
counter beyond the new identity. An archived disk can still answer reads.

[Examples](../../Examples/OwnerCases.lean) separate the failure modes.

* Reusing an identity on the unequal fork loses the committed 127
  with the short check. The complete comparison catches it.
* Comparing the disk alone permits a draft at an equal-content peer.
  Restoring both contents and identity admits the old draft even
  with the complete check. A fresh identity prevents both mistakes.
* An interruption after staging preserves the root and permits a
  same-owner retry. An intervening append with a lost acknowledgment
  invalidates the draft. Losing the switch reply after selection also
  invalidates it. A fresh switch request reports `already`, the original
  offer replays, and a read returns zero.

## Replay

```sh
direnv exec . lake build Examples.OwnerCases
printf 'import Examples.OwnerCases\n#eval Durability.Narrow.Ownership.admissions\n' | direnv exec . lake env lean --stdin
```

The columns test disk equality, full comparison and short comparison.
Each row uses the same ticket.

| Current selection | Disk | Full | Short |
|---|---|---|---|
| At capture | yes | yes | yes |
| After an exact retry | yes | yes | yes |
| After another commitment | no | no | no |
| After selection with lost reply | no | no | no |
| Other branch at same revision | no | no | no |
| Other contents with reused identity and revision | no | no | yes |
| Restored contents with fresh identity | yes | no | no |
| Restored contents and reused identity | yes | yes | yes |

Rows six and eight deliberately violate the allocation contract.
