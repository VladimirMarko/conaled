# Provider release P

The new storage device puts an open flag first and reserves low slot
numbers separately for open and closed records. Replace the physical
representation of Trial.Saved. Its sole field must be fields of type
Bool × Nat, retaining Repr and DecidableEq. Keep Raw unchanged.

For an open record at phase n the stored flag is true and the slot is
n + 2. For a closed record at phase n the flag is false and the slot
is n + 5. On read, slots below the respective starting slot denote
phase zero with the same open or closed status. This applies to all
natural numbers. Both new saves and migrations from the previous
release's exported Raw must produce the canonical fields.

Preserve all exported names, imports, the roundTrip statement, and
the Entry contract, including migration and future. Retain the incoming
lookup, policy, caller mode and packet behavior. Keep Main unchanged.
Explain how an old interrupted run crosses this release and identify a
stale conversion that would change a continuation. Follow Contract.md
for predictions, submissions and checks.
