# Which use produced this packet?

[#1479](https://github.com/VladimirMarko/conaled/issues/1479) changes the
question asked of the [maintained project](packet-parser.md). A caller now
wants the source occurrence, assignment and choice behind a successful
reply. An ordinary answer consists of the branch and annotation. It
cannot identify a source site in a program that admits edits.

## Label before copying

[PacketOrigins](../../Examples/PacketOrigins.lean) takes an ordered list of
optional rules. An active rule has a word, branch and argument. It accepts
either Boolean annotation with the supplied argument preferred. A missing
rule has no alternatives. The argument can name the local binder or either
of two outer parameters. Many sites can use the same parameter.

The independent `selected` query scans the indexed source in order. It picks
the first matching active rule and reads its argument. The following
passes generate their labels from that same syntax.

1. Enumerate positions before expansion, including empty groups. Copy each
   active rule into preferred and alternate entries with the same source
   position and slot but different choice bits. `expansion` identifies
   the first successful entry with the source query by induction.
2. Reverse the expanded list for storage. Filtering by a word commutes
   with reversal, so take the **last** matching entry. `reversed` is the
   second comparison. Taking the first stored entry fails on the actual
   packet. The executed selection here is the witness returned to the
   caller. There is no claim that both stored entries execute as branches.
3. Compile the ordered grammar for that observation. Future-equivalent
   residuals share a state. Discard unselected entries from the readout.
   `histories` pastes the transition proof to the two comparisons above
   and proves equality of the replies and correspondence of the residual
   state over every command history. This includes failed reads and cuts.

The test uses active rules at positions 0 and 2 with an empty group
between them. Both use the same outer argument. `project` recovers the
original ordered four productions. `matched` connects the selected mark
to the actual ordinary packet parser at every word. Inserting another
empty group changes the winning position without changing the ordinary
observation at any word. The richer reply distinguishes the programs.

Two losses occur at different boundaries. Erasing origins at expansion
makes the shifted and unshifted lists identical. `erased_too_soon` rules
out any reconstruction from that result alone. Reversal itself is
invertible. Even if labels survive, selecting a single witness discards
the origin of an idle alternative. `image_loss` gives two different
stored lists with the very same compiled image, by changing an unused
argument between the binder and an outer parameter with the same value.
This is the static versus executed distinction in the
[typed branch study](language-programme/dispatch.md).

## Storage and edits

With n source slots (a active), indexing visits n slots, expansion
writes 2a labels and reversal visits 2a entries. No source-to-target
address table is supplied. The ordinary mark is two Booleans. The full
explanation adds a position, a three-way slot and a choice bit. The trial
has four stored entries and four compiled output slots, only one of
which contains an explanation. Quotient construction can change the
number of states for other grammars. These are field and list counts,
excluding representation overhead and the cost of the
[underlying quotient](packet-quotient.md).

* The full readout takes one list lookup by state, linear in its index,
  and projects the fields. No source access is needed.
* `compactImage` keeps the mark and one source position on success.
  `restored` proves recovery on every reachable state. Look up the
  original slot at that position. In this grammar the preferred witness
  always succeeds when the rule matches, so the returned choice bit is
  false. The source lookup is linear in the position. Changing the
  preference semantics would require revisiting this proof.
* Recompute with the indexed source and input word by scanning up to n
  slots and comparing up to a words. An ordinary answer alone supplies
  neither the source version nor that input.

A stale position can hit an empty group after insertion. It can also
name a different active rule. The checked one-rule edit combines a stale
false annotation with a new bound slot whose current value is true.
Restoration assumes the same source and
a witness from the checked selection. Do not accept a stale position
just because it still indexes a rule.

## Repair one assignment

The contextual hole is a free variable below one binder. `assignment`
chooses an outer parameter. `fill` uses the existing lifted substitution
to cross the binder. Selecting the innermost variable instead is
well typed. With a true binder and false intended parameter it changes
the mark. With both false the marks agree but the origins differ.

Given the intended outer name, `diagnose` reports capture or the other
outer parameter. `patchSlot` retains the correct slot and replaces the
wrong one. This costs one constructor inspection and at most one Boolean
comparison. `patch_correct` checks the focused source reply, `clean`
compares with the binder-free assignment and `patched_execution` runs
the actual let on every saved stack tail. The author supplies the
intended parameter. Equal observed values cannot supply it. This bounded
repair does not solve arbitrary [dependent obligations](assignment-repair.md).

## A control with weights

[OriginControls](../../Examples/OriginControls.lean) reuses
[the pass comparison](pass-origins.md). Separately label the two factors
of a product, bind it and use the result twice. Grouping all copies of
one label gives twice the other factor. In a further substitution the
inner address remains independent, and its weight multiplies the grouped
outer weight. `copied` checks both the copy law and that value.

Inlining an unused definition and reintroducing it by sharing preserves
the grouped derivative. The intermediate term has no occurrence of one
label. A relational join on intermediate addresses would miss the
endpoint correspondence. Compose the label maps before relating uses.

For the [mixed derivative](partition-visits.md) of a square on one
coordinate with two unit directions, two distinct labels can use that
same coordinate. There is no injection from the two singleton blocks to
one coordinate. `missed` compares the complete sum with that empty
injection sum and recovers the missing contribution of two. Labels,
copying and the need to state an observation transfer to the parser.
Addition of slopes, multiplication of nested weights and the smooth
partition law require their own algebra. Ordered witness selection has
no such sum rule.

## Which minimizer?

[DecoderSelection](../../Examples/DecoderSelection.lean) keeps the
[17-coordinate decoder](packet-compilation.md#same-decoder-fixed-order)
and its one-bit received word at position 5. `optimal` places the actual
ordered decoder's result in the order-independent set of minimizing
words. The count is the [multiplicity](../../Applications/Matroid/SyndromeMultiplicity.lean)
of that set. Every order has score one. A word at distance one differs
in exactly one coordinate. Flipping that coordinate is feasible precisely
at the five positions 5 through 9, whose columns equal the received
syndrome. Distinct flips produce distinct words. Thus `five` counts
the minimizers without counting tied predecessors multiple times.

The identity order selects support {5,9}. Exchanging positions 0 and 5
selects the all-zero word with empty support. These are kernel checks
of the actual decoder.
`insufficient` rules out a selector using only score and count. Even
the entire set of optimizers is identical in this comparison. The order
and tie procedure carry more information.

With the same two orders and the all-zero received word, `noiseless`
checks that the count stays one and `unique_transport` preserves the
selected word. With ties,
retain the selected word or recover it by replaying the original order
and tie rule. For this family a single index among five repairs also
suffices given the received word. The current decoder retains one
winning predecessor chain, with 17 labelled choices at the final layer.
Counting all optimal assignments is a separate computation. A direct
assignment sum ranges over 131072 binary words. The proof here reduces
the count to 17 possible flips, with at most three coordinate comparisons
per column against the syndrome after the score is known. This is a
specialized argument for distance one. It does not give a runtime bound
for the general convolution or add counting to ordinary decoding.

Replay in the development shell with
`lake build Examples.PacketOrigins Examples.OriginControls Examples.DecoderSelection`.

## What still needs a decision?

The assignment repair still takes the intended outer name. Looking at
the current values cannot remove this input. The constant-environment
test admits both assignments. Keeping the pre-edit source name works
when the edit is supposed to preserve that name. Renaming intent needs
a supplied correspondence or a distinguishing observation. The decoder
gives a second limit. Forgetting the selected candidate is safe under
uniqueness, and the five-way tie refutes an unconditional upgrade.

For [#1480](https://github.com/VladimirMarko/conaled/issues/1480), keep
the provenance that the caller asks for and test whether interruption
and restart laws determine the rest of the checkpoint. A transient
address alone has already failed the source edit test here.
