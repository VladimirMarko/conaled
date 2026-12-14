## Contract assessment

Keep the old interface. Test the restricted bit for this grammar. In
`PacketInteraction.lean`, a tree consists of one selection under zero
or more unary packet binders. Index terms contain no packet operations.
By `encode_decode` in `FinalPacketComparison.lean`, this covers every old
uniform code. Consequently changing the interpretation of every `extra`
in a marked term changes exactly one leaf.

**First missing obligation.** Every old algebra admits a lift by copying
`extra`. Every old homomorphism then lifts by repeating its `extra` proof.
For independent choices of the fourth operation, a map must additionally
preserve that operation at every index. Necessity follows by testing a
single requested leaf. Take identical Boolean algebras with both old
selections false and binding returning its body. Give one lift a false
requested selection and the other true. The old identity map fails.
Sufficiency follows from `Code.uniform` in `FinalPacket.lean` applied to
the old algebras with `extra` replaced on both sides for marked programs.
A global fourth field imposes this equation on every extended map. The
restricted presentation needs it only when interpreting marked terms.

**Substitution.** Compute “ends in extra” by a Boolean algebra with binding
returning its body. Constant functions into its shift give a homomorphism,
so arbitrary substitution preserves eligibility. Retain the bit under
binding and substitution. Composition follows from `Code.subst_comp`.
Replacing the selection before shifting agrees pointwise with replacing
it after shifting by the substituted operation. Binding still uses
`liftSub`. A particular action on cached observations needs its own
compatibility. For example, use `inlineNonvar` for requested leaves of
`certified`. The meaning proof survives, but `selective_fails` in
`FinalPacketControls.lean` transfers to a requested variable under `bump`.

**Recovery.** Copying gives the old journal, exact quotation and arbitrary
stack-tail guarantee by erasure. Compare automatic and requested versions
of the staged nested outer selection in `FinalPacketLate.lean`. Both give
[8,16], fields (9,10) and identical syntax. A Boolean observer propagating
the leaf choice through bind distinguishes them. Thus even exact quotation
cannot recover the observation. The local `Program` also identifies them by
`eq_of_target_eq` in `OpenPacket.lean`. Quotation paired with a faithfully
emitted bit determines the restricted source by `Code.quote_reflects` and
proof irrelevance. This proves uniqueness on the image only. Flipping the
bit on an extra leaf passes eligibility, so prove the emitted bit equals
the source observation. Retain the converse control from `exchange.md`,
where deleting an unused binder preserves fields while failing exact
quotation and LF conversion.

Paper arguments from d4f0f204 and the shared brief. No Lean checks or
exposure to other assessments.
