# Durable state, software evolution and security contracts

This preliminary assessment extends [compositional durability](../durability-direction.md)
and [interaction research #196](https://github.com/VladimirMarko/conaled/issues/196).
It records source findings and proposed experiments, not new formal results or
an adopted storage architecture. Sources were inspected on 2026-11-29, with local
declarations at `bc9d77c7558470fddcfcf23c6804c4c4fcba74f7`. No Lean, Isabelle,
protocol implementation or benchmark artifacts were rebuilt.

Durability and software-version succession are independent optional capabilities.
A fixed-version durable component is valid. A live update can transfer volatile
state without promising crash survival. When a program requests both, its
upgrade must respect the durability observations and supported failures. The
shared research question is which semantic contracts compose, with which
retained information and assumptions.

## Typed persistence and the optional evolution boundary

A typed in-program realization can keep operations and data in one semantic
language. If untrusted values remain data throughout that path, there is no
conversion of those values into query-language syntax to inject through. This
is a proposed boundary argument, not a blanket security theorem about typed
programs: dynamically constructed commands or an unsafe external adapter would
introduce another boundary requiring its own proof.

Databases already support a related separation. PostgreSQL 18's `PQexecParams`
passes parameter values separately from the command string. Thus avoiding
string-built SQL is not unique to a new persistence architecture.
([PostgreSQL 18, §32.3, `PQexecParams`](https://www.postgresql.org/docs/18/libpq-exec.html))

For a program that also evolves, retained values may outlive the code and types
that originally admitted them. Direct typed retention still needs a connection
between versions when their representations or meanings change. Serialization
is one possible site of that connection; it is not its definition.

Two primary sources separate useful parts of this problem:

- Kitsune performs whole-program dynamic updates at explicit update points and
  migrates selected global/local state, with programmer-directed transformation
  when needed. This supplies a concrete comparison for control transfer and
  state migration; it does not establish our proposed durability composition.
  ([Hayden et al., TOPLAS 2014, author manuscript, §§3–4](https://www.cs.umd.edu/~mwh/papers/kitsune-journal.pdf))
- Protocol Buffers distinguishes binary wire safety from application compatibility.
  Its conditionally safe changes include widening an integer while restricting
  writes to the old range until readers have upgraded. Parsing success can
  coexist with information loss. The guide also distinguishes binary and JSON
  compatibility rules. ([proto3 guide, “Updating A Message Type,” especially
  “Binary Wire-compatible Changes (Conditionally Safe)”](https://protobuf.dev/programming-guides/proto3/#updating))

The proposed contract should therefore separate admissible old values, migration
of one selected state, new invariants, future transitions, and mixed-version
readers/writers. A successful state conversion alone settles none of the last
three without the corresponding laws.

## Universal migration, conditional migration and missing information

Let `A` and `B` be old and new state spaces, with invariants `IA` and `IB`.
Fix a required semantic relation `R a b`. A universal migration supplies a map
`m : A → B` and proves `IA a → IB (m a) ∧ R a (m a)` for every old state.
An equivalence additionally needs appropriate inverse/recovery laws. A useful
one-way semantic map need not have them.

A conditional migration instead supplies `m : {a : A // P a} → B`, proving
`∀ a, ∀ p : P a, IA a → IB (m ⟨a, p⟩) ∧ R a (m ⟨a, p⟩)`.
Deployment supplies evidence of `P` for the
actual immutable snapshot `a₀`. It need not prove `∀ a, IA a → P a`.
For an executable validator, prove that acceptance implies `P a₀`; accepting
every valid instance is a separate completeness requirement. Checking only
selected rows does not prove a whole-snapshot predicate without an additional
argument.

The following are proposed separating examples, not checked repository results:

| Case | Required evidence | Consequence |
|---|---|---|
| Rename a record field, retaining its type and meaning | Forward/backward maps and round trips | Universal representation equivalence is plausible. |
| Narrow integer range | Every value in the selected snapshot lies in the new range | This snapshot can migrate even when some valid old states cannot. |
| Introduce a uniqueness constraint | The selected snapshot has no conflicting keys | Admission must also preserve uniqueness after migration. |
| Require a previously unrecorded birth date | Evidence beyond the old snapshot, or a revised requirement admitting unknown dates | An exact date cannot be reconstructed from absent information. |

The last case has a short obstruction. Suppose two possible prior worlds `x`
and `y` produce the same retained observation `r x = r y`, but the demanded
answers differ, `q x ≠ q y`. Any deterministic recovery function of that
observation gives the same answer for both, so it cannot recover both correctly.
Randomization also cannot guarantee both exact answers with probability one
from the same input and random-source law. An independent archive or human
evidence can change the inputs; inventing a default does not recover the old
fact. Declaring a new default may instead be a valid, explicitly changed meaning.

This argument applies to forgotten ordering, identities, witnesses and probability
mass as well as ordinary fields. Equivalence is a claim to prove for named
observations. A quotient or summary may preserve everything one client needs
while preventing another client's recovery.

For evolution composed with durability, bind validation to the exact snapshot
that migration consumes. An immutable object or protected version token can
support this obligation; a row count alone cannot identify a snapshot. Concurrent
writes need freezing, a validated delta protocol, or another justified method.
Then specify publication, recovery before/after publication, retention of the
old representation, and rollback. Rollback after new-version writes is a new
compatibility question, even if the initial conversion was reversible.

The first bounded study should use a stopped writer and one immutable snapshot.
Compare an all-state conversion, a data-dependent conversion accepted for one
snapshot and rejected for another, and the indistinguishable-world obstruction.
Specify failures during validation/copy/publication only in the durable
specialization. Record later mixed-version operation as a separate extension.

## Relational invariants and recoverable presentations

Relational expressiveness is not exhausted by one SQL constraint facility.
Dave Voorhis's Rel implements Tutorial D; its [overview](https://reldb.org/c/index.php/read/overview/)
describes relation-valued variables, a programming language and constraints beyond
foreign keys and checks. Its [published grammar](https://reldb.org/TutorialD.html)
includes `TCLOSE` expressions and named database constraints. These are primary
comparison sources, not evidence that our proposed invariants survive concurrent
admission or recovery. The [architectural overview](https://reldb.org/c/index.php/read/architectural-overview/),
dated 26 June 2016, describes a typed Java virtual machine, relational kernel,
Berkeley DB storage and client sessions. That historical description is not a
verified inventory of a current release. No Rel runtime was tested here.

A bounded mathematical comparison should start with an equivalence relation
on a named carrier and a partition of that same carrier into nonempty, disjoint
blocks covering it. The relation determines its classes; the partition determines
whether two elements share a block. Recovery should retain the carrier and
recover the partition as a family of subsets, without introducing observable
block names. Storing only generating edges can lose isolated carrier elements;
storing the full reflexive relation retains them through its diagonal pairs. A
transitive directed relation need not be symmetric or reflexive and therefore
does not automatically define this partition contract.

Keep three possible observations separate: equivalence membership, the generating
edges, and ordered accepted requests. A partition can preserve the first while
forgetting which edges generated it and how many requests produced those edges.
Use a duplicate-edge example and two distinct generating graphs with the same
closure to reject recovery claims that forget that distinction.

The study should compare author obligations and finite representation costs for
membership, class enumeration and a merge producing the least equivalence
relation extending the old relation and requested identification. Returning the
universal relation satisfies equivalence laws but fails that merge specification.
An edge deletion that can split a
class needs more evidence than a merge-only structure retains. Require explicit
preservation under each admitted update; add concurrent updates and durability
only as separately stated compositions. This can test a relational realization
without presupposing a database engine, automatic indexing or a general optimizer.

## Security requires an attacker observation contract

Functional correctness alone can preserve outputs while adding a public event
containing a secret, or a secret-dependent access pattern. Those hypothetical
realizations agree on the functional result and differ for the attacker. The
research contract must therefore name who observes what and what is permitted
to leak before selecting a realization or optimization.

Abate et al. distinguish preservation of trace properties, hyperproperties and
relations between program behaviors against target contexts. Their robust
hyperproperty criterion requires the source security property against all source
contexts to survive all target contexts. This is a different obligation from
checking one closed execution. ([*Journey Beyond Full Abstraction*, CSF 2019,
§§2–4, particularly §3.1](https://people.mpi-sws.org/~dg/papers/csf2019.pdf))

Künnemann, Patrignani and Cecchetti extend robust compilation to computational
security. Definition 5 compares whole-program behavior through polynomial-time
environments. Definition 6 requires that whenever a target context linked with
the compiled program is polynomial-time, a source context exists whose linkage
with the source program is also polynomial-time and computationally
indistinguishable. The bounds apply to the linked whole programs, not merely
to contexts in isolation. Section IV separates behavior equivalence from
restrictions on programs and contexts, covering different security notions.
This prevents importing
perfect equality as if it were computational indistinguishability.
([arXiv:2401.15041v1, 26 January 2024, §§III–IV](https://arxiv.org/pdf/2401.15041v1))

The proposed security study should fix:

- A public observation, including any selected termination, timing, storage
  access, length, network or recovery observations, and a permitted leakage map.
- An adversary model: accessible state/interfaces, corruption and message
  powers, scheduling, adaptivity and computational bounds. Secret inputs and
  random-source assumptions remain explicit.
- The intended comparison: exact observation equality, equality of distributions,
  a statistical distance bound, or computational indistinguishability indexed
  by a security parameter. Equal supports do not imply equal distributions.
- A composition law whose intermediate observations, adversary quantifiers and
  randomness assumptions actually match. A simulator chosen separately after
  each trace is weaker than one simulator explaining the whole behavior.

Start with a finite secret/public-output example. Give two functionally equal
realizations, one exposing the secret in an admitted public event. Compare them
under functional and attacker observations, then specify a protected realization
and a distribution-level preservation obligation. For a positive finite case,
one secret bit XOR an independent uniform hidden bit gives the same public
distribution for either secret. State the one-use assumption and exclude the
hidden bit from attacker access. A second example should keep
the support fixed while changing probabilities. This establishes the needed
contract distinctions without pretending to implement production cryptography.

Confidentiality does not cover every cryptographic goal: authentication and
integrity require their own accepted-message, forgery and attacker contracts.
If durable storage is later added, investigate leakage from recovery and
retained metadata, rollback-induced nonce reuse, key rotation and old backups.
If software evolution is added, revisit the security policy and attacker
capabilities across versions. These are open composition questions; neither
capability is a universal premise of security-preserving compilation.

## Eiger-PORT+ as one optional protocol realization

Ghasemirad et al., [*Pushing the Limit: Verified Performance-Optimal
Causally-Consistent Database Transactions*, arXiv:2411.07049v2,
23 January 2025](https://arxiv.org/pdf/2411.07049v2), study TCCv, transactional
causal consistency with convergence. Their protocol supports read-only and
write-only transactions (§3). PORT means nonblocking communication, one round
and constant-size metadata for reads (§2.1), not optimality for every workload
or total resource measure.

The Isabelle/HOL result maps reachable protocol states into the abstract TCCv
model (§§4.2–4.4). Inverted commit timestamps obstruct a direct refinement with
their mapping. They first commute independent events to obtain the same
reachable states in a restricted model, then prove refinement. The Java
implementation is evaluated separately (§5); the paper explicitly distinguishes
model verification from testing an implementation (§6). Its
[artifact record](https://doi.org/10.5281/zenodo.14622073) is the identified
follow-up source; it was not rebuilt here.

Our proposed comparison should freeze transaction/client observations, then
test whether that reduction preserves them. Final-state reachability alone
does not justify preserving an added chronological trace, latency observation
or crash history. Select a small causal dependency, a conflicting-write case,
and an inverted-commit case; compare required hypotheses with local simulation
interfaces before extracting a shared helper.

Do not infer serializability, application-invariant preservation, atomic durable
external effects, Byzantine security or safe version upgrades from the selected
TCCv result. Treat any requested combination as an additional contract. This
protocol is a possible specialized realization when its isolation and target
requirements fit, with no mandatory place in every durable program.

## Local evidence and follow-up boundaries

The following statements were checked against local declarations, not only
historical notes:

| Existing entry point | Usable evidence and boundary |
|---|---|
| [Durability.Protocol](../../Applications/Durability/Protocol.lean), `SpecStep`, `Step`, `Related`; [Simulation](../../Applications/Durability/Simulation.lean), `Step.simulation` | Typed accepted history, separate cell persistence/root publication and recovery simulation. Payload type is fixed for each execution; no software-version transition is supplied. |
| [Encoding](../../Applications/Durability/Encoding.lean), `Codec`, `EncodedStep.simulation`, `Step.encode` | Optional codec round trip and concrete encoded/typed step connections. A round trip within one codec is not a schema-evolution law. |
| [DiagnosticProjection](../../Applications/Durability/DiagnosticProjection.lean), `Agrees`, `projection_preserves`, `synchronous_correct` | Exact-prefix delayed views and synchronous snapshots for one fixed schema/generation. A position alone does not establish cross-version snapshot identity. |
| [DiagnosticRelational](../../Applications/Durability/DiagnosticRelational.lean), `Accepted`, `relational_reach`, `ordered_rows` | Ordered records remain recoverable separately from set edges and closure. This is a useful starting case for information-loss comparisons. |
| [BehavioralCaller](../../Applications/Interaction/BehavioralCaller.lean), `vertical_coverage`, `order_not_recoverable`; [BehavioralTransport](../../Applications/Interaction/BehavioralTransport.lean), `interaction_compatible` | Coverage composition, a checked order-loss obstruction and shared-boundary interaction transport. These are not cryptographic leakage or computational-security results. |
| [Relations](../../SquareKit/Relations.lean), `RelRep`, `RelSquare`, `compose` | One-way relational preservation and composition, without demanding invertible representations. Additional migration or security laws still need proof. |

The bounded follow-ups are [conditional evolution #752](https://github.com/VladimirMarko/conaled/issues/752),
[security-preserving realization #753](https://github.com/VladimirMarko/conaled/issues/753),
[TCCv protocol comparison #754](https://github.com/VladimirMarko/conaled/issues/754),
and [relational presentation/invariant comparison #755](https://github.com/VladimirMarko/conaled/issues/755).
Each should deliver a reviewed specification with positive and
rejecting cases before requesting formal implementation. No universal migration
engine, security framework or database architecture is selected by this survey.

[#225](https://github.com/VladimirMarko/conaled/issues/225) retains durability
and its optional compositions; #196 retains the broader interaction and security
questions. The [pending-crash protocol](pending-crash-recovery-protocol.md) and
[#540](https://github.com/VladimirMarko/conaled/issues/540) must keep their
existing effect/receipt assumptions. [#581](https://github.com/VladimirMarko/conaled/issues/581)
owns a physical durable-peer realization. Retention/identity work initiated in
[#568](https://github.com/VladimirMarko/conaled/issues/568) remains separate
from schema migration. The [accepted-history](accepted-history-implementation.md),
[diagnostic](diagnostic-projection-implementation.md) and
[behavioral](behavioral-game-composition.md) records provide the prior evidence;
this note adds research questions without weakening those established contracts.
