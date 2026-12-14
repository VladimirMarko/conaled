# Defining an edit language and running it

**Try ordinary functions and predicates for a whole author project.
Keep the written program alongside a compact account of its effects.**
Test both against an independent Lean implementation with the existing
categorical stack compiler. The decision concerns the next experiment.
Whether a reusable language needs a primitive for models remains open.

## What changes the choice?

Take a document with a heading and body, both words of bits. Temporarily
append 1 to the heading, copy the heading to the body, leave the scope,
then append 0 to the body. Starting from `([0],[1])`, expect
`([0],[0,1,0])`. Leaving scope restores the original heading. Restoring
before the copy drops the 1. A copy from the wrong field can pass on
`([],[1])`. Check the selected tree and the all-input equation separately.

The [three questions](workflow-trial/brief.md) led to different proposals.

* [Contract](workflow-trial/contract.md) tests style restoration.
  An edit can render correctly on every starting document yet leak a
  style to the next edit. Two possible suffixes recover the necessary
  intermediate state. Doing nothing reveals the list. Stamping a mark
  also reveals the style. Neither observes the hidden stamp counter.
  Preserving every implementation field would reject a harmless counter
  difference. A local operation is a unary operator here.
* [Author and compiler](workflow-trial/use.md) uses two queues and a
  relative change of focus. The direct evaluator threads the document
  and passes focus to both children. The compiler swaps the two
  sections on entry and exit. A shared missing swap can fool a
  comparison between two compiled runs. Prove lowering against the
  independent evaluator. For a layout invariant, also exhibit a
  representation of every legal document.
* [Alternatives](workflow-trial/alternatives.md) removes the need to
  give a syntax at all for some clients. Each output selects an input
  field and appends a constant word. At `([0],[1])` the first bit of
  each output identifies the origin, and the rest is its suffix.
  This determines the transformation **among such rows**. A constant
  function returning the expected example can pass without belonging
  to that class. The [selector counterexample](probes.md) illustrates
  the same risk with actual emitted code.

Choose the last task first because it forces a choice of **what an
author may add**. The possible origin pairs of the proposed grammar
are identity and the two constant maps. They are closed under sequencing.
Restoring the heading fixes the first origin, so it cannot introduce
the exchange either. Two arbitrary rows allow exchange immediately.
Conversely a source interpreter can count attempted writes even when
the edit leaves no change in the rows. Keeping the rows alone changes
the extension options in both directions. Check these paper arguments
in the direct control.

The queue example already has more reusable operations than a fresh
language might. Retain its independent lowering criterion and defer
the queue adaptation until an invariant or focus problem warrants it.
Do not transfer its distribution law to restoration. An append inside
a local heading followed by a copy can affect the body. Restoring
between them changes the answer.

## Which obligations survive a change of presentation?

The coordinator's [checked control](workflow-trial/pilot.md) uses
a different scope with explicit saved values. It proves agreement on
stack code compiled from every open first-order term using the three
operations and identity interpretations. It assumes related environments
and preserves each run’s independent stack tail. For
a caller allowed to cut arbitrarily often, observing just the first
character after every script recovers the full text. A captured clip
can go unnoticed exactly when it equals the intended one. This checks
the compiler route and a distinction about observers. It leaves
authoring an independent language and its lowering to the next trial.

If a function chooses an element of every algebra, the type alone
does not justify recovery. In unrestricted Lean a choice can test
whether a law holds in that algebra. Membership of each answer in
its own generated set still permits inconsistent choices. Use
generation of the entire polymorphic program or naturality with
respect to homomorphisms, with raw trees available as an algebra.
For the latter, specialize to the fold out of trees. This forces
each answer to be the fold of the selected tree. The converse is
induction on that tree. The [uniformity experiments](answers.md)
distinguish what a chosen observation can recover. Keep equations
on interpretations separate from literal equality of trees.

## What does an author have to trust or supply?

The [five-point experiment](five.md) fixes the available argument
contexts and charges 72 lines of host exports, plus point constants,
an import and 60 lines of comparison evidence. Try to beat 72 lines
of new exports while letting the author choose the arguments to each
operation. Count imported adapters, checkers and changes to shared
libraries separately. Moving lines into a compiler or passing in the
whole semantics as a parameter would hide setup. Also measure what a
second author must repeat when the operations change.

* **Author.** Define the constructors as functions taking a carrier
  and handlers. Sequence gets two results and scope gets one. Choose
  the direct and row handlers, decoding relation, generation predicate,
  proof for each constructor, lowering and concrete program. Give the
  actual generation witness. A different proof of the same proposition
  may erase to the same result. Keep its text and dependencies for
  review. Compare the selected tree against the expected edit even
  if the printed answer agrees.
* **Library.** Try products, bits, words, equality rules, typed term
  builders and a stack correctness theorem. Pairs could be encoded
  with a consumer at the cost of proving reconstruction. Bits need
  only two cases. Words could be folds with a generation obligation
  and conversion at the target. Congruence and chaining follow from
  equality elimination. Removing the builders means exposing term
  constructors and their context indices directly. Without the stack
  theorem the author owes a compiler proof or must stop at denotation.
* **Reader and elaborator.** Keep the current binder and application
  syntax. Resolve names, emit qualified references and preserve the
  input bytes. Lean supplies dependent function typing, universes and
  conversion. Quantifying over carriers may require an additional
  universe. Fixing a list of interpretations instead loses the right to
  instantiate later at an unforeseen tree algebra. Restricting to
  simple types would also move the generation predicate and its proof
  out of the author's file. Try exposing a universe name before adding
  a binder or a model primitive.
* **Kernel and reviewer.** Check the emitted definitions and proofs
  with pinned imports and audit dependencies. Replay after a deliberate
  import change. An unchanged source can then denote a different
  operation. Compare against a separately defined grammar and check
  argument order, since type checking cannot establish the reader's
  intent. Keep the old and new emitted terms and diagnostics available.
* **Execution.** Compile products, projections and append operations.
  Check readback and the all-input equation before comparing actual
  runs, including a nonempty tail. A shared field-selection bug in
  lowering can leave two stack runs in agreement. Replacing the host
  append with lower-level code would need a separate refinement proof.

This trial adds no required concept of model, proof search or
optimization. Removing rows still permits direct evaluation. Removing
the source program forecloses later interpretations such as write
counting. Test the latter loss explicitly.

## Next commitments

1. [#986](https://github.com/VladimirMarko/conaled/issues/986) checks
   trees, rows, counterexamples and stack execution in Lean. Arbitrary
   input words, nested scopes and preservation of stack tails matter.
2. [#987](https://github.com/VladimirMarko/conaled/issues/987) asks an
   author to supply constructors, two meanings, laws, translation and
   a runnable program in one project. Charge every host export. A host
   definition implementing the edit language would leave only program
   authoring tested. Require an inspectable derivation. A direct path
   should remain meaningful without optional optimizations.
3. [#988](https://github.com/VladimirMarko/conaled/issues/988) freezes
   both interfaces before an independent setter supplies a change.
   Compare old-client changes, new host support, repeated proofs,
   failed attempts, evidence and review work. Prefer a route for this
   task if authors can make the change with the frozen support and
   reduce repeated work without losing evidence. If neither succeeds,
   isolate the smallest missing operation and test a library repair.
4. [#989](https://github.com/VladimirMarko/conaled/issues/989) tests
   a genuinely different observation with style and later edits. It
   asks whether the author can define the necessary comparison.

Three fresh contexts inspected the same pinned candidate. Each saved
its initial report before comparison. They shared repository guidance
and some inherited coordination messages. No model diversity or
independent usability result follows. The reports are paper analyses.
The coordinator checked the separate pilot without sharing it with
the assessors. The published revision adds unrelated Codex and CI configuration changes at
[4434a6e41aba54f26e77a48d2e4d8c9924937c3f](https://github.com/VladimirMarko/conaled/tree/4434a6e41aba54f26e77a48d2e4d8c9924937c3f).
