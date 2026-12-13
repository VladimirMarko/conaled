# What does it cost to make the choice inside the program?

[Issue #908](https://github.com/VladimirMarko/conaled/issues/908) fixes the
input to a natural x and a bit b. One program must compute both fields,
returning (x+1,0) when b is false and (x+1,x+1) otherwise. The bit is
encoded by 0 or 1. Read the fields directly from the stack.

[The Lean client](../../../Examples/FlagPacket.lean) proves that the
[original operations](../../../Examples/LanguagePacket.lean) cannot do
this. The categorical compiler and its stack target work unchanged with
a larger primitive vocabulary.

## Three observations give an obstruction

| x | b | required fields |
|---|---|---|
| 5 | 0 | (6,0) |
| 5 | 1 | (6,6) |
| 4 | 1 | (5,5) |

Give the compiler a pair representing up to two possibilities per scalar
input. One slot can be 4 or 5 and the other 0 or 1. Successor and doubling
map each possible value separately. Every scalar result therefore has at
most two possibilities. Each field of a product gets its own pair.
The second field above needs three values.

The proof of `two_values` instantiates
[relational compilation](../../../SquareKit/FirstOrder.lean) once on this
abstract input. Its preservation theorem covers each of the three concrete
inputs, including all intermediate products and let bindings. This avoids
another induction over terms as in the [initial probe](selection-alternatives.md).
The abstract result may overestimate the possibilities. Containment
suffices. The argument applies to any primitive vocabulary admitting the
two-value interpretation, including scalar unary functions and constants.

`no_old_program` uses [stack correctness](../../../Applications/Stack/Machine.lean)
to rule out the compiled image even on the empty stack. The result depends
on the input encoding and observation. It leaves arbitrary instruction
sequences, encoded inputs with a precomputed choice and other output
decoders open. The [previous client](selection.md) receives the selected
value itself, so its input already distinguishes all three outputs.

## A sufficient vocabulary

The new source consists of policies that keep the index, return zero or
choose between two policies using the same bit. Each denotes an element of
Fin (k+2) at every index k. The program binds k = x+1 once. The emitted
control places the low branch first. `quote_emit` recovers the entire source
tree including the branch order. A redundant nested test checks that two
extensionally equal controls remain distinguishable by quotation.

The extended instance embeds the old primitives and adds a zero constant
and a multiplexer. `mux_bit` states its behavior on encoded bits.
`mux_breaks_two` exhibits the specific obstruction at the multiplexer.
An abstract input covering flags 0 and 1, low value 0 and high values 6
and 5 cannot have an output pair covering all three. A constant alone is
covered by repeating it in the pair. The experiment leaves open which
other primitive vocabularies suffice.

`execute` preserves the selected fields and every typed stack tail for
every policy. Both branches are evaluated before the multiplexer runs.
This pure total language has no short-circuit guarantee. The primitive
interpreter supplies the operation, with no claim about hardware or cost.
The raw mux treats any nonzero number as true. The public `run` checks the
bit first, so an invalid 2 cannot pass via a valid output packet.

Run `lake build Examples.FlagPacket`, then try the following via
`lake env lean --stdin`.

```lean
import Examples.FlagPacket
open SquareKit.FlagPacket
#check no_old_program
#check execute_body
#eval ([(5,0), (5,1), (4,1), (5,2)] : List (Nat × Nat)).map fun (x, b) =>
  (run gate x b).map SquareKit.LanguagePacket.fields
```

The expected results are the table entries followed by rejection.

## What the author still has to supply

Compared with #902 the author now writes a control grammar, its dependent
interpretation, emission and quotation, primitive meanings and the proof
that lowering evaluates each policy correctly. Neither client changes
the existing CLI. These are observed obligations, with no timing claim.

The outer control is a new single-sorted language specified in Lean.
Its result supplies the newest variable of the original native body.
`typedBody` retains the compiled dependent type of the body.
`exact_quote` compares the pair of the recovered policy and the entire
translated body with the intended source policy and native translation.
`execute_body` checks that running the combined program agrees on all
stack tails with supplying the selected input to #902. The actual
combined program takes only x and the bit.

The original [native signature](../../../SquareKit/DependentPairPresentations.lean)
has no declaration for this control. Bringing it inside requires an account
of its type and computation rules, substitution and translation certificates.
[#909](https://github.com/VladimirMarko/conaled/issues/909) will test whether
these can be supplied as an ordinary theory extension. The argument here
leaves the design of a shared language core open.
