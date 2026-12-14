# Author assessment of #909

**Try the local extension.** Keep #908 for clients that need only the selected fields. For clients inspecting native derivations, the strongest reason to add syntax is that a bit variable and two ordered alternatives can remain in the same term as the index. Supplying one payload to `IndependentPacket.native` loses that distinction. At index 6 and a false bit, both a zero leaf and a test with a zero low branch supply 0. Even varying the bit cannot distinguish a policy from a redundant nested test with identical children. Preserve the tree through quotation before comparing values.

## Checked cost of one rule family

I used the generic `Rules`, `Form` and `TypedSubstitution` of `SquareKit/DependentTheoryMaps.lean` and `SquareKit/DependentTypedSubstitution.lean`. A private Lean probe extended the projection symbols by a disjoint sum and mapped the old declaration operations directly into the left summand. I checked a table of two computation rules, numbered by a Boolean b. Each takes the four premises Γ well formed, k of type N, y and n each of type B(k). It concludes

```text
Γ ⊢ branch(k, lit b, y, n) = (if b then y else n) : B(k).
```

This is an admitted equation of the proposed theory. Its substitution law was derived. Here is the recipe to reproduce the key test with `SquareKit.DependentProjectionPresentationSubstitution`.

1. Store each rule as a type A of argument names, a finite family of premise forms and one result form over A. For this rule take A = Fin 3 with k, y, n in order. Use a label consisting of the rule name, a scope V, a context Γ over V and an assignment a from A to expressions over V. Instantiate every form φ as `⟨V, Γ, φ.subst a⟩`.
2. Given a `TheoryMap` from this table to the receiving rules over the identity on judgments, implement `Local.step` for the table. For a typed σ into Δ, take the certificate at Δ with assignment `fun v => Expr.subst σ (a v)`. Rewrite the goal by `Form.subst_comp`. Graft the recursively reindexed premise at each occurrence, rewriting it by the same theorem. This works for **any** table in this format. No induction on branch expressions or extra substitution law per bit is needed.
3. Specialize to the table itself by `TheoryMap.identity`. In the telescope k, y, n, use four explicit proof holes for the four premises. Swap the last two holes. The false rule now concludes `branch(k, lit false, n, y) = y` at B(k). I checked this derivation and the raw inequality of the two distinct variables. This tests order even when both argument types coincide. The four premises remain open. No context formation or closed inhabitant follows from the two rules alone.

Lean accepted the generic step, both bit cases and the swap with existing imports and default budgets. Axiom queries for the specialized local proof and the two applications reported only subsets of `propext`, `Quot.sound` and `Classical.choice`. This was a focused probe outside the integrated audit. The author still had to prove substitution equations for the literal and four-argument constructor to recover familiar syntax, and supply four nested `Fin.cases` for the proof arguments. The general step does no type inference or boundary checking. A badly chosen result form would be equally stable.

## Where to spend the next proof

Use the shared-context recipe locally for multiple such rules if the setup pays off. Keep the rule names and named application helpers close to the client. The probe used `Rules` directly. To combine with `TypedSubstitution.sumStep` as written, expose a `Schema` with list premises and relate its positions to the finite family. This is extra adapter work.

The old pair rules have a different problem. `DependentPairDeclarations.declarationStep` accepts a declaration operation map and `TypedSubstitution.structuralStep` accepts an arbitrary signature. In contrast, `ProjectionRule` in `DependentPairJudgments.lean` fixes the projection signature, and its family premise changes context. Embedding all old proofs still leaves a fresh obligation when the substitution contains a new branch. `fullProjectionLocal` only quantifies over old expressions. Test the translated `IndependentPacket.native` **and** `beta` at that substitution using `TypedSubstitution.extendSource`, then lift under an unused binder. If using `Administrative.Proof`, keep the instruction explicit until local reconstruction and stability of remaining assumptions are established, as in #904. Neither embedding nor this table test establishes conservativity.

I saw the brief, the preliminary syntax feasibility result and the published packet experiments at `e7e1f170`. This exposed investigation is separate from #903. I did not check mixed pair reconstruction, an interpretation or the complete translation, and saw no peer reports.
