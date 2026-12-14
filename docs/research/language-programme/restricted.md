# Which monitor sentences have proofs?

In the [pinned calculus](subsystem.md#what-the-checker-accepts), RCA₀ proves
both the reversal and the fixed-width implication for the original
[closed sentences](sentences.md). It also proves the reversal with paths
given by function graphs. It cannot prove unrestricted monitor compactness.

| Claim | Checked evidence |
|---|---|
| Some set contains zero | [`memberProof`](../../../experiments/monitor-rca/LKContexts.lean) constructs a derivation. It uses the bounded witness ⊤ and no arithmetic axioms. |
| Compactness is equivalent to weak König’s lemma. A common horizon bound suffices for compactness. | [`targets`](../../../experiments/monitor-rca/LKMonitor.lean) supplies both missing countermodel properties to `conditional_targets`. Each proof type is inhabited. |
| The equivalence also holds with function paths | [`function_target`](../../../experiments/monitor-rca/LKMonitor.lean) proves inhabitation for this variation. |
| Compactness without a common bound | [`unprovable`](../../../experiments/monitor-rca/Sentences.lean) uses the computable countermodel and soundness. The new replay retains this negative control. |

The positive monitor results use classical reasoning. They give no
effective method to print the proof trees. [#998](https://github.com/VladimirMarko/conaled/issues/998)
takes up a smaller proof-file experiment under #761.

## The useful language choice

How should an author read a bit at an arithmetic expression? One might
just ask whether its value belongs to a set. That forces a decision about
what happens when two names stand for the same number. The first-order
equality axioms govern arithmetic functions and relations. They give no
such rule for a parameter standing for a set.

The existing compiler for arithmetic expressions [builds a graph](../../../experiments/monitor-rca/Graphs.lean).
It asks whether **some** output of that graph belongs to the set. The
following argument works for any test that already transfers, even
if it can have many outputs.

* Project a successful witness to its class. The class belongs to
  the direct image of the set.
* Conversely, a class in the direct image has a representative in the
  set. Use that representative for the output slot. The projected
  assignment is unchanged, so the test transfers back.

[`Portable.observe`](../../../experiments/monitor-rca/LKPortable.lean)
is this argument. In contrast, `bare_failure` duplicates the numbers
and tests plain membership with a singleton distinguishing two copies.
This refutes a transfer rule **for arbitrary slot assignments**. It
makes no claim that the duplicated structure satisfies induction, or
that a particular closed sentence fails.

The portable formulas are closed under the Boolean connectives and
both sorts of quantifier. The [monitor application](../../../experiments/monitor-rca/LKMonitor.lean)
checks the tables, windows, trees and paths from their component
formulas. The simplifier uses a local conditional discharge depth of
12 for these nested rules. The default left goals at the first total
table. The checked results use ordinary heartbeat and recursion limits.
[`exact_logic`](../../../experiments/monitor-rca/LKMonitor.lean) gives
a reusable equivalence between restricted provability and validity in
every small RCA₀ model for any closed portable formula.

## How a failed proof yields a model

1. [Finite contexts](../../../experiments/monitor-rca/LKContexts.lean)
   list formulas to make false. A refutation supplies a restricted
   derivation for every pair of free-name renamings, each with finitely
   many actual axioms. A closed sentence stays fixed under renaming.
   If adding either a formula or its negation led to refutation, cut at
   the same assignment, combine both axiom multisets and contract.
2. [Fresh names](../../../experiments/monitor-rca/LKFresh.lean) exist
   outside the support of a finite context and formula. Suppose a fresh
   instance could always be refuted. Give the fresh name index zero,
   shifting the old names by one. The resulting derivation is exactly
   the premise of the universal rule, contradicting the original choice.
   This works separately for number and set variables.
3. [Enumerate tasks](../../../experiments/monitor-rca/LKBranch.lean)
   deciding formulas and finding counterexamples to universals.
   Every finite part of the union occurs at a finite stage.
   The enumeration uses classical countability. It does not implement
   an arithmetic syntax code.
4. [Logical rules](../../../experiments/monitor-rca/LKConnectives.lean)
   interpret number quantifiers over terms and set quantifiers over
   names. The only set instantiations needed here are bounded
   membership atoms. The [truth lemma](../../../experiments/monitor-rca/LKTermModel.lean)
   inducts on logical depth. The resulting raw structure has a nonempty
   set domain and satisfies every deep axiom. Its equality can still be
   an equivalence relation on terms.
5. [Quotient the numbers](../../../experiments/monitor-rca/LKCover.lean)
   using Foundation’s first-order equality quotient. Take direct images
   of the sets. For **arithmetic schemes** pull each resulting parameter
   back. This requires a set in the raw structure containing every
   representative of every class hit by the original set X. It exists by
   bounded comprehension, using the formula “there is a y below x + 1
   equal to x and belonging to X”. The quotient arithmetic supplies
   the bound. The same bounded formula qualifies on both sides of
   the deep Δ⁰₁ scheme.
6. [Transfer the schemes](../../../experiments/monitor-rca/LKNormalize.lean)
   using those pulled-back parameters and arbitrary number assignments.
   This covers all parameterized induction and comprehension instances.
   Faithfulness now supplies an RCA₀ model. In particular this model
   has bounded Henkin comprehension and a nonempty set domain, as
   required by `counter_iff`. For the **sentence under test** use
   portability with direct images. Its failure survives.

Use the [isolated replay](subsystem.md#replay). The independent audit
covers the local derivation and all the new proofs at the same pin.
[#997](https://github.com/VladimirMarko/conaled/issues/997) concerns
the richer language with bounded until.
