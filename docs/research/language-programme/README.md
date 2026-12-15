# Building a language by changing a running program

[Programme #900](https://github.com/VladimirMarko/conaled/issues/900) asks how
an author can define languages, models and interpretations, compile a program
and inspect why its meaning survives. The [resource survey](../language-resources.md)
identifies existing implementations. This first experiment connects two of
them without changing either. **Keep the categorical compiler for this
fragment. Leave the choice of a common language core open.**

[The next author project](projects/README.md) brings imports, execution
and evidence together. Its binding example separates composition on
programs from a stronger local compatibility condition.

[Compile two nested scopes](scopes.md) starts with one author-defined
language, its direct and symbolic interpretations and an executable
that accepts two words at runtime. It compares direct Lean and
higher-order authoring and tests an independent change.
[Independent source correspondence](correspondence.md) checks the selected
references and actual lowering in both versions.
[Kernel replay](materialize.md) closes the validation and choice premises
for the single-pass file on captured records.
[Checking a supplied argument](frontier/README.md) compares agreement on
reachable declarations with the exact behavior a caller needs.
[Recovering a selected proof](auxiliary/README.md) compares named proofs
with checking one extracted helper at a specified occurrence.
[Reading a family of programs](family.md) recovers the scoped tree and
local action separately and transfers the result to free algebras.
[Semigroup identities](semigroups.md) uses the reader to prove a
completeness theorem, decide equations and transport them under binders.
[Recovery by proof](law/README.md) lets authors supply a scoped action
and a preservation theorem. It compares the resulting code with finite recipes.
[Named programs](named/README.md) keep repeated uses separate and
check one length without expanding every reference.
[Ordered queries](ordered/README.md) capture the current slots of open rows
and build an index without expanding the repeated uses.
[Sharing scoped iteration](sharing/README.md) keeps computed slots in
open code and derives sharp dispatch bounds for two installed programs.
[Sharing an argument](tariff/README.md) compares keeping a computed seed
with substituting it at each use in a repeated call.
[Associative iteration](addition.md) uses an explicit law to reduce binary
calls and bounds every competitor on the same signature.
[Compressed results](compressed/README.md) support queries on the
same compiled programs without writing out every letter.
[Author-declared operations](capability/README.md) recovers first-order
implementations from preservation and tests what a binary target can express.
[Recovery under equations](relative/README.md) separates a semantic class
from the executable choice of a representative.
[Inversion](inverse.md) gives an exact condition for implementing an
implicitly determined operation using the remaining signature.
[Bounded probes](bounded/README.md) recover a term for a natural request
on all finite monoids with a unary operation when one test succeeds.
[Recognizing implementations](recognition.md) relates deciding whether
any such test succeeds to searching a Boolean stream.
[Author recovery](rules.md) derives preservation from agreement and
installs a second algorithm using a two-sided unit.
[Universe choices](universe/README.md) checks how each selected
operation is instantiated, including two uses at different levels.
[Model extension and restoration](restore/README.md) recovers a handler
for involutions using a bit or a pair.
[Missing operations](partial.md) tests which symbols a handler really needs
and measures the cost of removing the others.
[Keeping shared bindings](compact.md) bounds the extra stack work
when an operation is missing.
[Stack assembly](assembly.md) emits identical instructions without
copying the earlier output at every step.
[Framed word results](frames/README.md) compares a composable output
with final decoding on a binary target without a point.
[Finite countermodels](finite.md) give small, independently testable witnesses
and characterize the principle needed when variables lack an equality test.
[Producing a witness](positive.md) distinguishes positive separation, a
checked observation and the principle needed to find a differing bit.
[Reusing proofs](reuse/README.md) separates the effect of fold uniqueness
from optional reconstruction of repeated arguments.
[Choosing arguments to omit](omit/README.md) compares local guesses,
ordinary wrappers and author-defined patterns.

[The next workflow](workflow.md) asks one author to define an edit language,
two interpretations and a checked executable. It includes three independent
assessments and a compiled control with explicit saved values.
[Two-field edits](document-rows.md) establish the direct baseline and
show exactly which summaries can be expressed by the edit language.
[One author file](edit-language.md) defines that language and proves
agreement through stack execution.
[Style and restoration](styles.md) discovers the exact state forced by later edits.
[The independent change trial](splice.md) asks both authors to extend
the language after setup freezes.
[Writing a program once](once.md) compares ordinary proof-carrying constructors
with explicit expansion of an introduction rule at each node.
[Extending a language](extend.md) retains old trees and checks the scope
of their proofs when the language becomes more expressive.

The [earlier comparison](next.md) asks authors to compare two interpretations
that share a component. It tests what needs a reader feature and what
author-defined functions can already express.
The [history experiment](histories.md) asks how much of a language
an author can define, including its program class and preservation laws.

The [ordered observation](observation.md) relates this author proof to
a scoped grammar and recovers all event handlers from one collection.

The [executable representatives](readback.md) compare ordered lists
with trees that support a change of answer algebra.

The [answer laws](answers.md) identify when the list or the number
of successes determines an observation.

The [scoped comparison](scoped.md) recovers the same observations
under simultaneous substitution and tests for captured variables.
[Author-defined binders](bindings.md) let the author choose the language,
the value restrictions and the meaning of a scope.
[Per-variable requirements](slots.md) determine which replacements
are admissible in one program.
[Shared checks](diagnostics.md) retain the position of the first failure
even when a name has both ordinary and value requests.

The [compiler comparison](lowering.md) runs those experiments with
two specializations per binder or a single compiled continuation.
[Stack sharing](continuations.md) reuses the continuation result when
the prefix has a predictable bit and compares dynamic work.
[First-order blocks](blocks.md) store one continuation per binder,
then compare calling it repeatedly with reusing results for equal bits.
[Pruning](pruning.md) sends result demand back through these binders.
One family still generates exponentially many entries for an empty answer.
[Correlated guards](correlation.md) remove that prefix and expose a harder
case involving two slots that hold the same value.

The [held-out observation change](change.md) compares a new pair of
event handlers supplied independently through expressions and Lean.
[Inspecting the oldest bit](front.md) goes beyond fixed edits and proves
an update law on every tail with the same reader.

The [independent payload experiment](selection.md) extends this result to a
computed index and an input chosen freely in its fiber.
The [flag experiment](flag.md) computes the choice internally and identifies
a limit of the original primitive operations.
The [native branch](native-bit.md) puts that choice inside the dependent
projection and recovers its ordered tests from the translated term.
[Branch models](branch-model.md) characterize expansion in a family
of interpretations and show why the old rules alone cannot guarantee it.
[Split semantics](split-semantics.md) compares all translated terms before readback
and shows when a projection model supports dependent splitting.
[Packet execution](feeds.md) decides when the policy alone suffices
and recovers the supplied arguments when necessary.
[Independent guards](guards.md) separate the packet, the decisions
and the variable read at each decision.
[Reflection](reflection.md) recovers old proofs for four families of
questions, even through a new intermediate term with no old substitute.
[Independent inputs](colors.md) extend reflection to multiple variables
in one fiber by varying a two-color interpretation.
[Identifying inputs](merging.md) characterizes which typed name substitutions
preserve every answer under dependent binders.
[Computed substitutions](computed/README.md) decide when replacing inputs
by open terms preserves every rejection, including under a changing fiber.
The [compiler reversal](reversal.md) tests which local laws follow from
correctness and separates that question from [trace compactness](compactness.md).
The [weak arithmetic proof](subsystem.md) shows that simple monitor
compactness is equivalent to weak König’s lemma in every RCA₀ model.
Some computable sequences of monitors have no computable common trace
even though every finite group has a satisfying window.
[Bounded until](until.md) extends the reversal to every Boolean monitor
in the original grammar and compares direct evaluation with expansion.
The [sentence comparison](sentences.md) proves nonderivability of simple
compactness. The [restricted proof transfer](restricted.md) establishes
provability of the reversal and the fixed-width implication.
The [rich sentences](rich-proofs.md) recover both results for bounded
until and rule out a vacuous implication from missing evaluators.
A [binary proof file](proof-file.md) reconstructs an explicit derivation
for a parameterized induction instance and a set containing two given numbers.
The [rule elimination experiment](elimination.md) checks when authors can
introduce new proof instructions while retaining the same native judgments.
The [context experiment](contexts.md) tests open substitution through
the first-order compiler’s existing let binder.
[Guarded choices](guarded-choices.md) extend this to dependent finite
slots and compare two presentations through stack execution.
[Named choices](named-choices.md) put those slots in a runnable program
with replayable evidence for every admitted intermediate value.
[Uniform choices](uniform.md) admit the same body at every legal input
or exhibit a failing argument and the choices preceding it.
[Local equations](sharing.md) let the proof refer to a binding repeatedly
without reprinting the expression each time.
The [independent extension trial](interaction.md) tests whether proofs
about binding and a new selection survive when the changes meet.
The [LF exchange](exchange.md) checks exact substitution independently,
including a lost binding that execution cannot detect.
The [late interpreter](final-packets.md) records the values of retained
packet bindings without changing the existing programs.
[Requested selections](origin.md) preserve a source distinction
that the exact emitted code loses. [Packet branches](branches.md) separate
the marks needed before execution from what one run can reveal.
[Explicit branches](dispatch.md) run typed stack blocks and show the
extra law needed to control a branch through a representation.
The [proof recovery trial](inference.md) compares user-defined proof
recipes with direct applications and native Lean search.
The [named FIFO cursor](cursor.md) tests these ideas on two physical
layouts where different positions can contain the same value.
[Exact recipe replay](recipe-replay.md) separates a correct observation
from the choice of proof and input witnesses.
[Occurrence tracking](occurrence.md) changes the interpretation to
follow the chosen item and report its deletion.
The [held-out weaving trial](held-out.md) asks a fresh author to
choose an extension and define its interpretations after the freeze.
[Whole families](families.md) recover all weaving rows and all legal
second choices, with an optional table representation.
[Counted traversal](traversal.md) compiles the loops and compares their
cost with host enumeration. [Optional sampling](sampling.md) tests when
the compiler can store a prefix of each row after adding a new operation.
[Sampler inference](sampler-inference.md) recovers that permission from the term
and measures when checking it outweighs the saving.
[Finite theory files](theory-files.md) let an author supply a vocabulary,
models, observations and comparisons without editing Lean.
[Shared label operations](factoring.md) compare the direct check with
a table derived from the first interpretation or supplied by a generator.
[Checked source reuse](reuse.md) amortizes tokenization across several
proofs while preserving the original file and request indices.
[Admission under substitution](admission.md) checks the entire route
and distinguishes legal inputs from legal results.
[Relations between different carriers](relations.md) let a file author
choose which values may correspond and test a route through a third model.
[Overlapping labels](overlap.md) explain those pairs and show the effects
of group edits. [One exception](exceptions.md) can suppress a comparison
while keeping both original reasons for it.
[Middle witnesses](traces.md) retain a particular intermediate run and
can also check a search order or uniqueness.
[Authored translations](translations.md) give one vocabulary a meaning
by programs of another and run the composite through the stack compiler.
[Comparing paths](comparison.md) checks agreement up to labels across
different models and interpretations, or replays a separating input.
[Least comparisons](forced.md) derive the output pairs forced by the
required inputs and isolate extra pairs required by labels.
[Sharing a suffix](shared.md) checks which proofs two routes select
and where their compiled outputs differ.
[Executable explanations](extraction.md) recover a common typed
source and check both compiled runs.
[Disputed pairs](explanations.md) check extracted trees, exclusions,
permission bounds and coverage against two actual input files.
[Simultaneous assignments](assignments.md) separate proof choices
from shared operation images and check which edits require new proofs.
[Author-defined comparisons](expressions.md) use typed functions to
share a transformation and to prove joint enclosure of rational results.
[Changing carriers](carriers.md) reuses a single proof for interval
arithmetic and two compiled FIFO representations.
[Constructing a model](tables.md) compares building a four-cycle
and two operation mappings in typed expressions and table files.
[Recovering the cells](lookup.md) proves lookup and both round trips
for complete tables of arbitrary supported signatures.
[Five points](five.md) compares authoring by functions with raw rows and
direct Lean, including an image that exchanges its arguments.
[Checking binding](binding.md) detects an incorrect translator that
passes its own replay and separates the selected syntax from the result.
[Variable depth](probes.md) gives the sharp observation bound and
checks actual binding across fresh names.
[Authored equations](equations.md) test a law in a model, exhibit a
counterexample and transport a proof from declared axioms.
[Proof scripts](proof-scripts.md) select image proofs by name and
identify a single stale proof after an operation changes.
[Prepared inputs](prepared.md) let several requests reuse checked text
while comparing each current file against the prepared version.
[Checking characters](characters.md) compares two ways of renewing
exact text evidence when the author edits one line.
[Choosing an input proof](input-cost.md) compares inline and prepared
character proofs for new requests and repeated checks.
[Binary proof replay](structural.md) makes the structural steps between
an image and its named proof explicit and editable.
[Proof proposals](proposals.md) draft both proof maps, display alternative
dependencies and check whether two cited laws are necessary.
[Local repair](repair.md) keeps valid proof choices and compares assumption
use across affected clients before replay.

## Try the first program

In the project shell at the repository root, run

```sh
lake build Examples.LanguagePacket
lake env lean --run scripts/LanguagePacket.lean 2 input x let y double x let x succ y second x > /tmp/Packet.lean
cat /tmp/Packet.lean
lake env lean /tmp/Packet.lean
python3 scripts/test-language-packet.py
```

Each word is a command argument. Give a natural input value, then
`input NAME`, zero or more `let NAME OP NAME` bindings with `succ` or
`double`, then `second NAME`. Names are single arguments compared literally.
Each right side sees only preceding bindings. The [resolver](../../../scripts/LanguagePacket.lean)
substitutes its resolved tree for subsequent references, newest first.
This is a nonrecursive abbreviation mechanism. There is one free slot
`$0` in the resulting tree. The author writes no Lean for a program in this
fixed grammar. Adding a new rule currently requires host changes.

The example resolves to `succ(double($0))`. This gives 5 and the packet
constructor increments again, selecting 6 in `Fin 8`. Try
`input x let x succ x let y double x second y` at 2 to get 7 in `Fin 9`.
Try `input x let y double y second x` to get an unknown name at token 6
(counting from `input`). Even an unused right side must resolve.

The output is Lean source. Comments show the resolved expression, derivation
builder, target code, actual instruction listing and computed observation.
The first example specializes [compiled_image](../../../Examples/DependentPairSharedClient.lean)
to check the native derivation comparison, exact target quotation and
execution together. The second checks the displayed answer using
[replay](../../../Examples/LanguagePacket.lean). Change the inner 6 to 0
in the last line. The packet is still well typed and Lean rejects the equation.
The [process tests](../../../scripts/test-language-packet.py) exercise both
replays and independently specify expected trees and diagnostics.

## Where the proof reaches

* The [existing code](../../../Examples/DependentPairSharedCode.lean) and
  native derivation keep their dependent meaning. The new lowering sends
  indices to naturals and packets and selected results to pairs of naturals.
  `recover_fields` recovers **every** packet, including (6,0).
  Recovery checks the bound and rejects (6,8).
* `lower_correct` covers every code tree of the three phases at every
  input. The compiler can bind the constructor's successor once and use
  that value twice. The elimination already retains both components.
  [FirstOrder](../../../FirstOrder.lean) needs only products, let, variables
  and two primitives here. The additive target cannot interpret successor
  on ordinary naturals because its terms preserve zero.
* `execute` uses [stack correctness](../../../Applications/Stack/Machine.lean)
  on the actual translated code and retains every typed stack tail.
  This is a theorem about the Lean instruction semantics. The CLI runs
  that interpreter. Lean supplies datatypes, recursion, equality, proof
  checking and execution. The shell, parsing, rendering, build and runtime
  remain outside the proof. Replay starts from a resolved tree and repeats
  no name resolution or proof search. Comments are unchecked. Compare the
  tree with the intended input before trusting a successful replay.

## Decisions after the challenge

All three assessments answered the [same brief](brief.md) independently
with the prior proposal visible. These are initial reports from before the
implementation. Shared starting assumptions limit the independence of their
recommendations. None measured a new author's effort.

1. The [compiler assessment](compiler.md) proposed the bridge above.
   Its critical objection survives the proof. Every current constructor
   selects its own index. Correct recovery of arbitrary pairs does not test
   whether lowering would retain a different selection. Start
   [#902](https://github.com/VladimirMarko/conaled/issues/902) by freezing
   the compiler and changing the source. Require two values at a fixed
   index and a failing copy implementation. Report the smallest interface
   change that was actually necessary.
2. The [alternatives assessment](alternatives.md) proposes a different
   test, adding a new constructor independently of a binder. Keep both
   experiments. A runtime choice tests information flow. Independently
   added rules test repair of proofs when features meet.
   [#903](https://github.com/VladimirMarko/conaled/issues/903) compares
   contextual LF and modular rule proofs alongside the explicit and
   combinator accounts in [#870](https://github.com/VladimirMarko/conaled/issues/870).
   A further candidate is [tagless-final interpretation](https://okmij.org/ftp/tagless-final/).
   Ask an author to supply evaluation, quotation and lowering as interpreters.
   Can a new interpretation recover exact syntax, including two distinct
   terms with equal denotation, without reintroducing a closed grammar?
   Keep looking beyond these traditions whenever an experiment depends on
   a feature they all assume.
3. The [foundations assessment](foundations.md) gives two parallel tasks.
   [#904](https://github.com/VladimirMarko/conaled/issues/904) asks if an
   extension can be eliminated from proofs of old judgments. It starts
   with a derived rule. A general consistency claim would need a specified
   metatheory and a much stronger argument.
   [#905](https://github.com/VladimirMarko/conaled/issues/905) asks which
   local laws universal compiler correctness forces over an explicit base.
   The [checked reversal](reversal.md) includes two countermodels when
   weakening that base. [#910](https://github.com/VladimirMarko/conaled/issues/910)
   checks the structural compactness reductions. Neither task blocks running programs.
4. Transfer to [the FIFO cursor](https://github.com/VladimirMarko/conaled/issues/906)
   before extracting common interfaces. Compare with direct Lean, count
   author laws and repairs separately from setup and test
   [inspectable proof recovery](https://github.com/VladimirMarko/conaled/issues/869).
   Reserve an unseen domain for [#871](https://github.com/VladimirMarko/conaled/issues/871).
   A repeatedly missing operation with failed library encodings is evidence
   for considering a primitive. A convenient implementation alone leaves
   the specification open. Retain multiple languages when their contracts
   diverge.

Record the observation, failing control, surviving assumptions, replay,
author edits and next decision on the issue for each experiment. When
a counterexample refutes the goal, preserve it and revise the question.

### Correction to the proposed countermodel in the foundations report

The initial sketch leaves pairing underspecified. Ordinary pairing of
stored functions would also break the [pair law](../../../FirstOrder.lean).
Pair two tagged successors at zero and the stored functions produce (1,1)
where the two denotations give (0,0). This would confound the test of
dropping composition compatibility alone.

For #905, restrict the vocabulary to successor. Store
`x ↦ (denote f x, denote g x)` with a clear tag for pairing, even when its
inputs have tags. Keep composition on the stored functions and clear its
tag. Composing successor after identity at zero then yields 1 instead of
the denotation's 0. Every compiled term has a clear tag and the
correct stored function by induction. In particular, primitive application
always uses composition and pairing sees clear compiled inputs.
The [checked examples](../../../Examples/FirstOrderReversal.lean) now
verify both invariants and every retained law.
