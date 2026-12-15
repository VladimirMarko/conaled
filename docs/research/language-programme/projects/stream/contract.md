# Exact agreement for a streaming parser

**Retain the indexed rules for the trial. Keep the selection policy explicit.**
A parser residual can change its witness type on each letter and carry
memory in its value. The existing construction laws cover that shape.
The stock parser and trie algebras already make particular choices. A
different choice needs its own comparison with the intended meaning.

## What the existing proofs buy

At `7ea99c644583ec8d11d61971c53b54927a667c94`, in `Applications/Languages`,

* `Witnesses.lean` defines `Concat` with both words and their parses.
  `Star` retains the ordered list of parsed words. `derivativeStarIso`
  keeps every empty factor before the first consuming one. Compare
  decisions in the same `P w`, mapping along an explicit witness
  isomorphism if necessary. Merely exhibiting the isomorphism leaves
  the two selections unconstrained.
* `Parser.lean` uses left priority in `Decision.sum`. In `Parser.derive`,
  concatenation tries the nullable left operand with the right derivative
  first. Star selects zero leading empty factors, and `nullable` selects
  the empty list for star. These choices are visible. For example, put
  `L = ε + a`. By these equations, `L · L` on `[a]` picks the split
  `([], [a])` with tags left and right. The opposite split also parses.
  This calculation is a proposed public control.
* `Decision.test_correct` gives recognition for **any** decision in
  that fibre. To compare a new policy with the independent regex
  recognizer, identify `P` with `witnessLanguage r` or prove the
  corresponding inhabitance equivalence after resolving local definitions.
  Then use `ParserBridge.lean`'s `witnessLanguage_correct` and
  `recognize_correct` with decidable letter equality. The existing
  `recognizers_agree` specializes to `compileProofParser`.
* `IndexedCompositional.lean` gives `recovered` and `recovered_tree`
  for the stock rule with parser leaves and decidable letter equality.
  `recovered_trie` admits arbitrary trie leaves under that same rule.
  `ExactRewrites.lean`'s `contextual_exact` and `contextual_tree`
  require exact parse equality at every word within **each hole's**
  depth, including holes above a cut. They cover repeated holes.
  `Examples/ExactParserRewrites.lean` exercises fusion in a repeated
  context and opposite epsilon tags despite agreement on every Boolean
  query. `Examples/IndexedParserComposition.lean`'s
  `resetting_cut_fails` catches dropping an empty factor.

## Local obligations for a changed policy

The following are proposed arguments. Fix the policy separately for
each comparison. If two policies disagree on a selected witness, they
cannot both satisfy the hypotheses of `Rule.compare_observations` in
`SquareKit/ObservationComposition.lean` for the same term, leaves,
algebra and native behavior on that path.

1. State the intended choices and memory updates independently of the
   generated run. At index `(P,n)`, observe `Decision (P [])`. A letter
   at positive depth gives a state at `(derivative P a, n-1)`. Place
   memory in the state or in parameters of the residual constructors.
   Specify what happens to retained operands, fresh occurrences and
   resumed occurrences. Cutting depth preserves the selected observations
   within the smaller bound. It consumes no letter.
2. For a direct fold, prove the leaf map preserves head and successor,
   and each constructor's head and successor satisfy `Rule.Compatible`
   for the policy. Include constructors introduced only by derivatives.
   `Rule.fold_morphism` and `Behavior.observe_morphism` in
   `SquareKit/IndexedCompositional.lean` then give all finite paths.
   `WordPathObservation.lean` supplies the exact word decoder for the
   existing behavior. If representations differ, a relation containing
   initial pairs, equating heads and closed under each letter also
   suffices by path induction. Prove closure through the constructors.
3. For open replacements, quantify over every further well-sorted
   environment and every allowed incoming memory at each use, or prove
   a reachable invariant closed under all uses. Compare every permitted
   suffix. For the stock semantics, close the remaining variables first
   and apply `contextual_exact` using `Term.bind_assoc`. For a fixed new
   rule there is a route that avoids assuming a morphism out of the
   original holes. Form a family of pairs of replacement terms agreeing
   on all typed paths under the lifted rule. Give each pair its common
   head and pair its successors. Agreement follows at stop and is
   inherited by prefixing a request to each path. Both projections are
   now morphisms into the lifted behavior. Label the context leaves by
   these pairs, apply `Rule.bind_morphism` to each projection and compare
   through the common context via `observe_morphism`. Flatten nested
   substitutions by `bind_assoc`. This derives congruence for the fixed
   signature and rule, including duplication. A separate scope argument
   must identify the binding of each occurrence.

A rule sees child outputs and can use original or successor slots.
A policy inspecting hidden child memory can distinguish two children
whose entire decision tries agree. Such an inspection needs an exposed
observation or a stronger relation with a constructor preservation proof.
If the two children have identical heads yet require different parent
heads for the same operation, `Rule.out` cannot implement that contract.
This would change my recommendation about the observation interface.

## Decisive test and runtime boundary

For every admissible prefix `u`, return an executable residual at
`(derivativeWord P u, n - u.length)`. Prove by induction on the prefix
that resuming on any fitting suffix `v` returns the exact decision for
`u ++ v` under the same policy. Check the memory transition separately.
An empty suffix still has a decision at zero budget. A further letter
there exhausts the budget. A negative head refutes only the current
word and cannot generally terminate the stream. If larger budgets
promise the same answers, prove restriction coherence across runs.
`WitnessTrie.lookup_truncate` concerns a single trie. Independently
constructed tries can select different empty parses at different depths.

Run the frozen change through a repeated nested binding and a split
stream. Require a reachable continuation where resetting memory breaks
the intended selection while recognition agrees universally. Check
binding and policy references even where outputs coincide. The draft
`InspectEntry.lean` checks just five direct entry references. It cannot
detect redirection inside the executor.

For small letters and fixed `P`, the draft `ProjectEntry.lean` can in
principle return a word paired with `Option (Decision (P word))` and
remaining depth. See `ParserSelection.semanticAnswer` for the tagged
decision precedent. Distinguish exhaustion from `some (.no …)`. A
projection needs a theorem connecting it to the typed result and a
separate executable continuation test. The entry proof covers neither
argument conversion nor display. Keep the ordinary typed route available
for the actual residual, whose native trie type lives one universe higher.

This independent source inspection used the issue, brief and five
manifest-matching private drafts. I saw no other assessments and chose no
held-out change. I ran no Lean checks. The #279 trials tested an observer
on an existing exact relation. They supply no evidence about authoring
a changed transition policy or replaying a residual.
