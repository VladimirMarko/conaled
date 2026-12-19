# Packet maintenance contract

Use Lean with the repository toolchain. The baseline parser and protocol
are those of #1475. The installation uses the four live phases and
compiled table from #1476–1477. The lookup resolver is the fixed
occurrence from #1268. The only local modules are Provider, Entry and
Main. Read those, this contract, the task brief and, if needed, the
following public dependencies in the pinned checkout.

* Examples/PacketParser.lean supplies the independent recursive command
  spec, successes, witness meaning and interruption history.
* Examples/PacketQuotient.lean supplies the packet grammar and phase law.
* Examples/PacketReplay.lean supplies both observation modes, checked
  image replay via Checks and Linked, and direct_checked.
* Applications/Stack/GrammarTable.lean supplies the direct compiler.
* Examples/Lexical.lean and Examples/LexicalWork.lean supply the resolver
  and its read log. The occurrence stays fixed. No path moves.

Keep Main unchanged. Maintain the exported definitions and theorem
statements of Entry, including all quantifiers. Keep the local instance
selection implicit in selected. Do not replace a lookup with a constant
or drop a proof. No new axioms, holes, native_decide, resource overrides,
discovery imports or editing dependencies. Ordinary Lean terms, literals,
the direct compiler and calculations by hand are all permitted.

## Independent intent

Read the ordered providers on each release. Resolve entry through pick,
checking the local alias, failed local name, order and all provider misses
up to and including the first successful binding. The winning name must
agree with the inferred Choice and the proof used. First prefers true,
second prefers false. Only [true,false] succeeds. Branch returns
some (false,false), exact returns some (false,preference). Other words
return none. A change may preserve all branch replies but invalidate the
selected evidence. Keep exact policy evidence in either mode.

Raw = (phase,closed) is the interchange format at the command boundary.
Phases 0,1,2,3 represent [], [true], [true,false], and all other words.
A prior saved register is exported via its old restore. Reload using the
new migrate. Never replay the prefix as a substitute for migration.
Prove migration on all raw inputs. Test both closed bits. Use the old
cut (1,false) from the first command of interruption and resume the
remaining five commands, including the closed feed. The caller owns
any unconsumed input. Keep replies in order, including rest and status.
A fresh full run uses the current policy throughout. After a change
only compare its continuation with the migrated run.

## Checks and scoring

Use check.py SOURCE in the repository's lake env. It builds Provider,
then imports it in Entry, then imports Entry in Main and runs it. Every
invocation has an empty local installation. Main inspects inferred and
proof terms, checks 48 cases against an independent answer function,
and prints the actual checkpoint and continuations. Extra held-out
checks use --expect after submissions freeze.

Before the first check record which declarations, observations, evidence,
and saved values you expect to survive. Predict any stale selections,
failed reads, changes and required migration. Before any repair record
what you expect the repair to fix. Preserve every submitted source
state, including failures. Give a clean goal with hypotheses separately
from repair notes. Explain changes at source positions. Do not read
other attempts or held-out tests. Six check.py invocations and 30
minutes per arm, including optional advice. No other Lean runs.

Score separately by clean replay. Record the lookup path, inferred
selection, proof used, table and policy admission, installed execution,
ordered answers, physical saved fields, decoded residual, universal
migration and future proof. Missing proofs, wrong intent, invalid
certificates, timeouts and execution failures are distinct outcomes.
A successful build alone does not establish the requested change.
