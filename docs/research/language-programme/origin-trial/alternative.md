# Ask only for the operations a program uses

Try two source types. Leave ordinary `Code Γ` untouched. Define
`Requested Γ` as old code whose terminal selection is `extra`. Within
this type that selection always means an explicit request. Give the reviewer
a sum of the two types. This is equivalent to the proposed guarded Boolean
by splitting on the bit. Its advantage is visible at the call site. For the
requested branch an author can supply **just binding and explicit selection**.
Even the automatic selector is unnecessary.

In `PacketInteraction.lean`, every packet tree has exactly one leaf. Each
binding takes an index and a single packet body. Index substitutions cannot
insert packet operations. Define the terminal test by an old Boolean algebra
with false for host, true for extra and identity on bodies. Use
`FinalPacketComparison.lean` (`uniform_iff`, `Code.subst_tree`) to relate
the test to the tree and show substitution preserves it. For requested
code fill both old selectors with the requested one. This agrees with
replacing only extra, by induction excluding the host case. Test this by
varying the unused host implementation. A future binary packet constructor
allowing mixed selections would invalidate the one-bit argument.

The first new comparison obligation is that the map commute with explicit
selection at every index. Together with binding this builds an old `Hom`
between the two filled algebras in `FinalPacket.lean`. Use the same new
equation twice. A fourth field in the shared algebra would also revisit
`Hom`, `shifted`, `Hom.shiftedMap` and interpreter literals. The split
leaves all four sites alone but needs the subtype proof, dispatch and a
way to lift nested builders such as `Late.nested`. Every old interpreter
can default to extra. The default forgets provenance. A custom handler
still owes its substitution equation for a claimed action on results.
Try `selective_fails` from `FinalPacketControls.lean` on the requested
branch alone.

Compare both branches on the staged free read in `FinalPacketLate.lean`.
Expect identical quotation, journal [8,16], fields (8,9) and preserved
tail at 3, with opposite reviewer answers. Even a local certificate
collapses the pair by `Program.eq_of_target_eq` in `OpenPacket.lean`.
Exact quotation plus the branch determines the source on this image by
`Code.quote_reflects`. A flipped bit can still describe another valid
source. Check the branch against the originating program. Keep the
unused-binding deletion in `exchange.md` as the converse control where
equal fields and branch miss a changed quotation.

Paper assessment at d4f0f204. I did not run Lean, measure migration costs
or consult other assessments. The brief disclosed the Boolean proposal.
