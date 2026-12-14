# Alternative for #924

Keep the file experiment for another iteration. Keep the typed open terms, substitution, compiled execution and relation lifting as shared machinery. Treat finite tables, prefix bounds, equality of numeric labels and the choice of comparison algorithm as one application. The strongest evidence is that two distinct ways of proving primitive compatibility can certify **the same parsed source, route and program**, including closure of both outputs and comparison for all open terms. A new syntax or another preservation field would buy little for this case.

## A checked control

In `rows.theory` the binary operation returns its second argument in L and exchanges 1 and 2 in that answer in R. The labels are 0,1,1. The program swaps the initial variables by simultaneous substitution under a let. Its final call uses the bound result as first argument and v as second. At x=0, v=1 the outputs are 1 and 2, legal below 3. At x=1 or 2 only v=0 is legal and both return 0. The swapped body is checked under the original limits. The swap need not itself send legal pairs to legal pairs. The models ignore the first argument, so this exercises binder handling but cannot detect every capture error.

* Frozen `compare pass client 0 1` reported 1 ~ 2. The separate `emit pass client` and `refute strict client 0 1` replays passed. Only the positive certificate gives the quantified conclusion. The strict refutation uses concrete legal answers.
* Model B maps second arguments 0,1,2 to 0,1,0. Even B compared to itself fails despite both closure checks passing and sample 1 ~ 1. Arguments (0,1) and (0,2) are related but give labels 1 and 0. The last example in `Factor.lean` proves that no common operation on labels can implement this table. Testing just corresponding rows would accept B. This is a control against a cheaper but unsound alternative.
* `Factor.lean` instead proposes a **single operation on labels** f and checks each concrete input pair in each table against it. For our client f returns its second label. `factor_law` derives the existing `Law` using congruence. Conversely `recover_factor` takes a function r picking a representative for each used label, requiring only o(r(o(x))) = o(x). Applying L at the representatives and observing the answer supplies f from any passing binary law. Unused labels are unconstrained. The forward proof needs no representative. These are checked implications for arbitrary binary tables of this shape. No new requirement is needed on a model for the forward check.
* `sound` converts that check, exact signature and direct-edge checks, and both original `Closed` checks to `Certified` through `certify` in `Examples/TheoryReplay.lean`. `via_factor` proves it for the actual file using default budgets. The query adapter covers one binary operation and no intermediate models. It preserves the full `Query.Guarantee`, including different related inputs, via `Laws.preserves` in `Examples/FiniteTheory.lean`. No new binding, substitution or compiler semantics were introduced.

## Consequences and next test

Use a proposed f as optional evidence. Keep the concrete tables. Replacing them by f alone loses the strict discriminator above. It can even lose legality information since a bound of 2 admits 1 and rejects 2 despite identical labels. This factorization exploits equality of labels. An arbitrary relation as in `SquareKit/FirstOrderComparison.lean` need not be reflexive or transitive, so that file's general relation lifting deserves separate treatment. Reusing `Preserves.trans` with a different notion of comparison would require checking the existence of an intermediate related input and composition of output evidence.

The current binary decision in `Examples/FiniteTheory.lean` ranges over four arguments. For three values it visits up to 81 tuples including rejected antecedents. The alternative visits nine pairs with two output equations each, plus f evaluation. These counts are combinatorial bounds only. In one warm project-shell run checking the generated positive replay took 5.050 s wall and checking all of `Factor.lean` took 5.107 s. The latter includes building the adapter and proofs. No speed or author advantage is established. The alternative currently costs a Lean adapter and a supplied f. The frozen file requires neither.

Next try inferring representatives once from the finite label list and emitting a reusable proposed table on used labels. Compare against the current checker at larger sizes and across multiple edges sharing an observation. For each edge check against the same observed operation where justified, replay the same named claims, retain the distinguishing row on failure, and measure inference, replay and adapter cost separately. Include sparse labels, a zero bound, and a binder-sensitive nonprojection. Defer any migration until this reduces recurring work. No file-level inference, general relation composition, or extension to arbitrary signatures has been implemented here.

## Reproduction and scope

Base 75473bc8, snapshot 236a2e73. Compared the three Examples modules, comparison module and script in the checkout bytewise with the snapshot. Used supplied prebuilt modules and Lean 4.35.0. From the root after building Examples.TheoryReplay, run

```bash
lake env lean -EhasSorry experiments/theory-files/Factor.lean
```

Only `via_factor` had its axioms printed, yielding propext, Classical.choice and Quot.sound. No acceptance build or exhaustive audit.

The first attempt to expose the concrete parsed obligations with `change` hit maximum recursion depth. Numerals in the negative example also needed explicit pair types. After annotating them and raising only that theorem's recursion depth to 2048 the conversion hit 200000 heartbeats. Following the indexed certificate case in `docs/research/dependent-elaboration-cases.md`, proving the implication generically before instantiation passed without overrides. Final cleanup removed two unused table definitions.

Exposure included the shared brief, inherited coordination messages, repository guidance, worked example, frozen design and signals example, and the repository casebook. No other assessment read or agent consultation. This is an isolated mathematical and replay control. No independent author study, external technical claims, known model configuration, token attribution, or evidence of general productivity gains.
