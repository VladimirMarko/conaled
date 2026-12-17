# Can independently supplied compiler interpretations compose?

Yes for the two combinations in #1369, with different obligations. Keep
the ordinary compiler. Reuse a local layout equivalence when the consumer
needs the actual change. Use a directed guarantee when a consumer only
needs enclosure. Neither experiment required changing an existing compiler.

## Freeze and boundaries

We froze the entire library at
[2088a8fb](https://github.com/VladimirMarko/conaled/tree/2088a8fbfda0f4f7660f2a6f01a93ad0a5c0a82d)
before selecting the examples. The coordinator specified integer arithmetic,
an update program, arbitrary stack tails and the existing instruction tariff.
A separate integrator chose the carrier, local installation, compatibility
proof and order comparison. After seeing that design the coordinator chose
the module namespace, wrote the concrete clients and separately ran the
second combination. No new interface was negotiated with the original
component authors.

There was considerable prior agreement. The
[arithmetic vocabulary](../../SquareKit/Arithmetic.lean) deliberately serves
several targets, and the incremental and stack compilers already consume
the same typed terms. The [earlier pipeline](../../Examples/ArithmeticPipeline.lean)
compares stack recomputation with a separately interpreted change. The
[measured interpreter](../../Applications/Stack/MeasuredRealization.lean)
already accounts for the ordinary code it runs. None of these facts alone
establishes that running bytecode computes the selected change.

## One term, two orders

Take `Arithmetic.shared`, which binds p = xy and returns p² + x.
For the simultaneous edit (2,3) → (3,2), the measured program returns old
value 38, change 1 and charge 40. The actual product change is zero,
including the mixed term. Dropping that term here would change the answer.

[The adapter](../../Applications/Incremental/MeasuredStack.lean) works for
any typed term with the supplied incremental primitive laws.

1. Compile a term using the [incremental target](../../Applications/Incremental/Core.lean).
   Its square produces the whole old output and the compiler's chosen change.
2. Alternatively select the ordinary typed stack program first. Pack the
   old input and its change together at every scalar. Execute every primitive
   using its old operation and finite-change rule, then unpack the output.

`layout` converts between a pair of trees and a tree of pairs, recursively
shuffling products and handling unit. Transport through this equivalence
cancels at intermediate objects. The existing soundness theorem applies
once to this interpretation and once to the old value. `run_eq` identifies
the full result of the second route with the first, including the particular
change even when updating would forget its identity. The same equation
preserves the arbitrary paired tail and prices the very program executed.
`run_update` then applies the square. There is no reverse compilation from
an arbitrary semantic function.

[The integer client](../../Examples/UpdateStack.lean) connects that square
to ordinary stack execution. `agreement` allows different saved tails over
the respective carriers. Equal instruction count does not imply equal work.
One multiplication dispatch can compute an old product and three products
for its change, plus additions. Packing, unpacking, host arithmetic, cache
installation and bit complexity are outside the unit instruction tariff.

## First failed law and local repair

Using [two independent interpretations](../../SquareKit/FirstOrderPaired.lean)
would feed the second multiplication only (d,0). The local square would
require the same change to turn 0 into 0 for (0,0) and into 1 for (0,1)
when d = 1. Even adding the old product to the available information fails.
`independent_fails` and `missing` rule out these interfaces. Pairing is
useful for the layout, but the second operation must see old inputs.

For edits of x alone retain y and the old product. Ordinary multiplication
on (d,y) gives exactly the change selected by the general interpreter.
`recover` proves any exact change emitter from a retained summary and d
can recover y by requesting d = 1. This determines required information,
without requiring a particular storage representation. The history theorem
covers every list of integer edits from a correctly initialized product.

| Route | Stack instructions | Observation |
| --- | ---: | --- |
| Shared expression, ordinary or full update | 40 | Per execution, any saved tail |
| Project both inputs, rebuild pair, multiply | 12 | Ordinary, any saved tail |
| Multiply an already packed pair | 2 | Ordinary, also used for the repair |
| Repaired product history | 2 per edit | Plus one host addition per edit |

The shorter code comes from removing redundant projections. Plain
recomputation with packed inputs takes two instructions too. The repair
lets the caller drop x, with no demonstrated speed advantage. For edits
to both inputs that cache contract would fail.

## Second combination

[SecondIntegration](../../Examples/SecondIntegration.lean) joins
[demand cleanup](../../Applications/Stack/DemandCompiler.lean) with
[rational interval certification](../../Applications/Intervals/Arithmetic.lean)
and measured execution, independently of the change adapter.
For a unary scalar term, either enclose the original then transfer along
the cleanup equation, or clean first and certify the result. For every
related point and box, both certificates enclose the same actual cleaned
execution. It preserves the point result and saved tail, with no more
instructions. In the checked empty-tail example, projecting the first
component of (x + (−x), x²) drops the unused square and reduces 29 to 11.

Pointwise equality is insufficient to transport exact box identity.
On [−1,1], x + (−x) gives [−2,2] while constant zero gives [0,0].
This separate replacement illustrates the limit of the pointwise law.
The cleanup pass itself is not claimed to perform that replacement.
A caller requiring identical interval output would need an additional law.

## Integration cost and replay

There were zero changes to frozen implementations. The first adapter took
one new 77-line file, including its proofs and imports, with no new scalar
laws or syntax induction. The integrator needed three Lean attempts, first
making the intermediate layout explicit for inverse cancellation, then
closing the remaining reflexivity goal. The coordinator removed a redundant
import. The integer file adds the comparison, separation and restricted
history proofs. A direct reduction in the shared client hit the default
elaboration budget. Factoring out the integer change equation kept that
budget unchanged. The second client uses the existing cleanup, measurement
and containment laws with no new primitive rules. It repeats the term,
input and tail indices and supplies the point-in-box premise. These are
source obligations, not a controlled comparison of integration time.

In the development shell run

```sh
lake build Examples.ArithmeticPipeline Examples.MeasuredStackRealization Examples.DemandSupport \
  Examples.UpdateStack Examples.SecondIntegration
lake env lean --stdin <<'LEAN'
import Examples.UpdateStack
open Examples.UpdateStack
#eval show IO Unit from do
  for x in [-2,-1,0,1,2] do
    for y in [-2,-1,0,1,2] do
      for dx in [-2,-1,0,1,2] do
        for dy in [-2,-1,0,1,2] do
          let m := change Arithmetic.shared x y dx dy [.base] ((7,-5),())
          let a := maintain y (x*y) [dx,dy]
          IO.println s!"{x} {y} {dx} {dy} {m.1.1.1} {m.1.1.2} {m.1.2.1.1} {m.1.2.1.2} {m.2} {a.1} {a.2}"
LEAN
```

All 625 rows matched a separate integer calculation. After the four inputs,
check f(x,y), f(x+dx,y+dy) − f(x,y), 7, −5, 40, (x+dx+dy)y and 4, where
f(x,y) = (xy)²+x. The final two fields treat dx and dy as successive edits
of x only. The sample exercises execution in addition to the general proofs.

Retain the measured update adapter for compatible first-order terms.
Defer a common interface beyond existing squares and soundness laws.
The next discriminating case is an update with input-dependent discovery
and a changing retained representation (#1344), where code length alone
cannot account for the cost of selecting work.
