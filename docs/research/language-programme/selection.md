# Preserve a caller's choice at a computed index

[Issue #902](https://github.com/VladimirMarko/conaled/issues/902) asked
whether the categorical compiler can preserve a dependent payload when
the index no longer determines it. **Yes.** Use one more input, check its
dependent type at the source and keep its value through lowering. The
[checked client](../../../Examples/IndependentPacket.lean) changes no
existing grammar, compiler, proof checker or instruction. The bounded
[command language](README.md) still accepts only its original programs.

## A distinguishing example

Take a natural input x, compute k = 2x + 2, then take y in Fin (k + 2).
Build the dependent pair (k,y) and project its second component, retaining
the index needed to interpret it. At x = 2, the same instructions must give
all three valid results below. The last input is outside the source type.

| Supplied y | Fields on the stack | After recovery |
|---|---|---|
| 0 | (6,0) | The old client's `wrongAnswer` |
| 6 | (6,6) | Its `answer` |
| 7 | (6,7) | The largest element of Fin 8 |
| 8 | (6,8) | Rejected |

To reproduce, run `lake build Examples.IndependentPacket`. The following
can then be checked via `lake env lean --stdin`.

```lean
import Examples.IndependentPacket
open SquareKit.IndependentPacket
#check typedTarget
#check targetBeta
#check index_insufficient
#check replay_original
#eval [0, 6, 7, 8].map fun v =>
  (readBack twiceThenTwo 2 v).map fun p => (p.1, p.2.val)
```

`execute` quantifies over all arithmetic expressions in the old fragment,
both natural inputs and every typed stack tail. It determines the actual
fields even for a malformed payload. `replay` proves recovery against
`direct` for every admissible input and `readBack_eq_none_of_out_of_bounds` proves rejection at
the decoder. There is no input validator here. At any index the two values
0 and 1 are valid. The theorem `index_insufficient` uses them to rule out
every prediction based solely on the index, including copying.

## Where the work went

* **Direct Lean.** Take y at its dependent type and form the packet. The
  bound is part of the input. This gives an independent specification.
* **Source.** The original five-rule fragment admits only the particular
  section t. Use the [native telescope](../../../Examples/DependentPairTypedClient.lean)
  with a new last variable of type B(e) for the computed expression e.
  Weaken the index derivation, obtain the other component by lookup and
  assemble the pair and second rules. `native` retains the type depending
  on the first projection. `beta` separately identifies the chosen value.
* **Translation.** The new client has one outer form, second of a pair.
  Its `target` and `withPayload` consume the same compiled index tree and
  use the newest variable. `exact_quote` checks the whole elimination
  expression before lowering. `typedTarget` and `targetBeta` use the
  actual native compiler, including its motive. This checks a particular
  construction, with no interpreter for arbitrary native derivations.
* **FirstOrder.** Rename the old lowered index past a new slot and pair
  it with that slot. The existing
  [evaluation law for renaming](../../../SquareKit/FirstOrderSubstitution.lean)
  and [index lowering](../../../Examples/LanguagePacket.lean) give
  `eval_withPayload`. The [stack theorem](../../../Applications/Stack/Machine.lean)
  supplies the instruction proof. No new primitive or target law is needed.
* **Going back.** Compute the successor of e and substitute t(e) for the
  new variable. `originalTyped` checks the substitution. `specialized`
  recovers the original dependent judgment, `target_original` the exact
  quoted term and `replay_original` the result for all e and inputs.
  This says nothing about equality of derivation trees or instruction lists.

## What to generalize next

All three initial assessments used the [shared brief](selection-brief.md)
independently. For publication the alternatives probe uses the repository’s
Lean naming conventions. The initial statements and arguments are unchanged.
They saw the existing programme. These trials give no
estimate of author diversity or general productivity.

The [contract assessment](selection-contract.md) required a beta witness
as well as an exact quote. The [independent author](selection-author.md)
checked the variable-index version using a two-constructor tree and two
loads. I replayed that isolated probe and retained the more general
computed-index version above in the integrated audit. The one fixed outer
form made the auxiliary tree unnecessary here. Both implementations repeat
family formation and numbered premise assembly. Try to eliminate this work
when changing the context again in [#870](https://github.com/VladimirMarko/conaled/issues/870).
The current evidence supports reusing the native rules. It does not yet
justify a universal description of dependent languages.

The [alternatives assessment](selection-alternatives.md) supplied a
different question. Can the program compute the choice from a numeric
flag? Its focused Lean probe, replayed separately, rules out the requested
three observations with the old unary primitives and direct field layout.
This result concerns the term language and input encoding. It gives no
reason to change the stack machine. [#908](https://github.com/VladimirMarko/conaled/issues/908)
will check that boundary against a sufficient primitive instance. Until then
the flag proof is a standalone experiment outside the integrated audit.
