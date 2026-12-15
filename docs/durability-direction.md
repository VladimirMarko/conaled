# Compositional durability

Investigate durability as a realization of program semantics. Authors should
state what must survive, which observations are permitted, and which failures
the guarantee covers. Reusable constructions should connect those requirements
to persistence, recovery and coordination mechanisms while allowing specialized
representations. The project owner established this research direction on
2026-10-29; it does not select an implementation architecture.

The motivating concern is that choosing a database can make its operations,
constraint language, query facilities and failure guarantees shape the program.
We want to investigate how much of that choice can instead follow from the
program's requirements. An embedded database remains a possible realization;
avoiding a separate process alone does not answer the semantic question.

Data structures and storage mechanisms are optional realizations enabled by a
target's capabilities. Managed memory, allocation, a filesystem and byte streams
are not universal premises. Distinguish ordinary retained state, persistent
versions and survival across specified failures; one does not establish another.
Serialization is one possible technique at a representation boundary. A direct
typed retained-state model may need no codec, but still needs explicit retention,
ordering, publication and recovery laws.

## Requirements and realizations

Keep the following distinctions available to authors:

- The program's meaning: valid states, transitions, mathematical relations and
  externally observable effects.
- Durability requirements: what acknowledgment commits to, admissible failures,
  permitted recovery histories and conditional progress.
- Realizations: representations, storage operations, recovery procedures and
  distributed protocols, together with their preservation contracts.

For example, a program might preserve accepted inputs for replay, persist a
result before publishing it, or preserve evidence that an external effect has
already happened. These are candidate requirements with different obligations;
none is the mandatory representation of durable computation.

Mathematical invariants, including ones involving transitive relations, should
be specified independently of storage layout. Whether to compute a relation,
store its closure or maintain a specialized representation is a realization
question. Query expressiveness, invariant enforcement under concurrent updates,
and invariant preservation across recovery need separate assessment.

## Composition and optimization

Independent durability does not establish atomicity of a joint operation. A
hypothetical pair of persistent components can each recover its own update while
a crash leaves only one side of an intended transfer recorded. The research
must identify the composition obligations and mechanisms that exclude such
histories. Distribution adds environmental and coordination assumptions that
must remain visible in the contract.

Local optimization is justified only relative to observations and dependencies
that other components rely on. Compare distinct realizations of the same
contract, including their client proof obligations, retained information,
storage traffic, synchronization and recovery costs. Semantic equivalence alone
does not establish a performance improvement or an optimal representation.

Arbitrary queries may serve diagnostics rather than operational behavior. A
reconstructible, delayed diagnostic view could have a separate observation
contract; an immediate consistent snapshot could impose stronger requirements
on authoritative state and publication. Neither separation nor staleness should
be assumed acceptable without stating the consumer's requirements.

A traditional relational database is a candidate specialization combining
query, constraint, transaction, introspection and runtime evolution requirements.
Recovering a bounded instance would test the generality of the constructions.
A complete derivation, universal optimality and automatic inference of weakest
requirements remain unestablished hypotheses.

## Evolution, security and protocol requirements

Durability, software evolution, cryptographic protection and distributed
interaction are independent capabilities. A fixed-version durable component
need not support upgrades; a live state transfer need not survive crashes.
When a program requires several of these capabilities, investigate their
compatibility laws without imposing that combination on other clients.

For evolution, distinguish lossless representation changes, directed changes
of meaning, enrichment requiring new evidence, and deliberate information loss.
Compare migrations valid for every old state with migrations justified by a
predicate checked on a particular snapshot. Separate the reusable correctness
theorem, evidence about the snapshot and the protocol binding that evidence to
the state actually migrated. Missing historical information cannot be recovered
by declaring a conversion. Retain the historical meaning and decoder contracts
needed for compatibility without making release identifiers or version-control
history substitutes for those contracts. When evolution and durability are
combined, include interrupted upgrade, recovery metadata and continued operation.

Typed in-program operations can avoid an executable query-text interface.
Encoding typed values for storage is a separate representation choice, with
its own decoding and validity obligations. Neither typing nor removing a parser
establishes authorization or cryptographic security. Security contracts must
identify adversary capabilities, permitted observations and leakage, and any
computational or environmental assumptions. Functional preservation alone does
not establish preservation of observation distributions or resistance to timing
and memory-access leakage. Mathematical channel hiding does not prove physical
inaccessibility.

Protocol realizations should expose the isolation, communication, failure and
progress properties they provide. Specialized distributed protocols and direct
single-writer modules can both be useful; persistence alone requires neither a
network nor an autonomous database service. Assess protocol costs under named
workloads and models, and distinguish protocol verification from conformance of
an executable implementation or physical storage system.

The [preliminary comparison](research/durable-evolution-security-protocols.md)
records primary-source evidence and bounded investigations. It selects no
universal database architecture or mandatory combined capability interface.

## Verification and research method

Follow preservation obligations through serialization, storage ordering,
publication and recovery, rather than ending at an assumed database contract.
Keep remaining runtime, operating-system, device and environmental assumptions
explicit. A proof about a storage model does not establish that a physical device
implements it. Recovery during further crashes and representation evolution
must be covered or explicitly excluded from each bounded result.

Start with primary-source comparisons and discriminating examples. Reuse current
interaction, refinement, observation and resource constructions where their
actual hypotheses fit. Avoid requiring a universal effect language, canonical
log, database replacement or new package hierarchy before examples establish
the need. New formal claims follow the repository's checked-example, statement
review and build/audit requirements.

## Evidence and ownership

The [preliminary research](research/compositional-durability.md) compares prior
work, current local contracts and remaining questions. It is an assessment, not
evidence that the proposed durability realizations have been implemented.

- [#225](https://github.com/VladimirMarko/conaled/issues/225) owns this direction
  within the broader [interaction and recovery research
  #196](https://github.com/VladimirMarko/conaled/issues/196).
- [#226](https://github.com/VladimirMarko/conaled/issues/226) owns the next
  contract/composition assessment and bounded crash-recovery experiment design.
- [#227](https://github.com/VladimirMarko/conaled/issues/227) owns specialization,
  diagnostic-query contracts and representation/cost comparisons.
- [#194](https://github.com/VladimirMarko/conaled/issues/194) retains its existing
  external-process and filesystem consumers. [#174](https://github.com/VladimirMarko/conaled/issues/174)
  and [#177](https://github.com/VladimirMarko/conaled/issues/177) own shared
  data-structure and resource questions; [#36](https://github.com/VladimirMarko/conaled/issues/36)
  owns the broader internal-language direction.

GitHub Issues hold acceptance criteria and dependencies. Completion of the
preliminary survey does not complete this direction or gate all related work.

## Bounded assessments and next experiments

The [recovery assessment](research/durability-contract-experiment.md) specifies
an accepted-history experiment with log and checkpoint/tail realizations,
conditional encoding, and explicit retained-cell/atomic-root assumptions.
[#240](https://github.com/VladimirMarko/conaled/issues/240) delivered the
[bounded semantic implementation](research/accepted-history-implementation.md).
The [storage and diagnostic comparison](research/persistence-diagnostic-specialization.md)
adds freshness, snapshot and workload distinctions;
[#241](https://github.com/VladimirMarko/conaled/issues/241) delivered the
[projection extension](research/diagnostic-projection-implementation.md).
These results do not establish a production storage system, arbitrary schema
evolution or cryptographic protection. Their target and resource questions
reuse the [capability assessment](research/data-structure-target-capabilities.md)
and [resource assessment](research/data-structure-resource-contracts.md).

The owner requested further investigation on 2026-11-29:

- [#752](https://github.com/VladimirMarko/conaled/issues/752) assesses
  [conditional data evolution and recovery](research/conditional-evolution.md)
  and proposes a two-entry journal experiment for a narrower input range.
- [#753](https://github.com/VladimirMarko/conaled/issues/753): cryptographic
  observation contracts and security-preserving realizations, under #196.
- [#754](https://github.com/VladimirMarko/conaled/issues/754): verified transaction
  protocols as optional realizations, under #196 and coordinated with #225.
- [#755](https://github.com/VladimirMarko/conaled/issues/755): invariant-rich
  relational capabilities across relation and partition representations.

These issues own research and bounded follow-up specifications, not completed
Lean capabilities. [#581](https://github.com/VladimirMarko/conaled/issues/581)
retains physical durable-peer feasibility; the new work does not duplicate it.
