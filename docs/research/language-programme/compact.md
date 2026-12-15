# Removing calls while keeping shared bindings

Start with [literal restriction](partial.md) when the selected syntax matters.
For a program that mentions a missing operation, test `check`. A positive
answer is enough to call [`compact`](../../../SquareKit/FirstOrderCompact.lean).
It accepts the same single typed argument as `reduce`, including nested
products, and needs no representative of the base type.

Consider a pair containing the result of a long computation and a missing
constant. Reading the left component should preserve the computation's
internal bindings. Evaluating the program on optional syntax instead can
substitute the definition of a shared variable at each use.

## What gets kept

`prune` traverses a term under a context of availability marks. Each base
leaf carries either a present mark or a missing one. Replace a missing
leaf by unit in the new type, retaining all product nodes. Pairing and
projection follow the same paths. A let translates the bound expression
once and passes its marks to the body. A variable still points to the same
binder. No substitution is needed.

Keep a primitive application only if the symbol is available and every
input leaf is present. Otherwise drop the entire application, including
its argument, and build a product of units at its output shape. For a
unit result this produces exactly unit, even if the available primitive
would have received a missing input. A primitive on a *complete* input
can still be called when its result goes unused.

`prune_mark` agrees with the original two-value test. `prune_eval` says
that running the translated code on a projected environment gives the
projection of the original result. Complete inputs and outputs recover
their original types and values. Thus `compact_sound` gives agreement
for every full algebra. The translation uses only available symbols.

What if the provider has no extension on its carrier? For example, an
empty carrier cannot interpret a constant. `Implements.collect_eq` applies
to **any** implementation satisfying the full-algebra specification.
Lift the available operations to optional values and let missing calls
return absent leaves. Injection of present values commutes with each
available operation. By naturality and the specification, collecting
the original program's partial result succeeds and returns exactly the
provider's evaluation of the implementation. This also gives a way to
compare two implementations on such a provider.

## What the compiler pays

[Stack bounds](../../../Applications/Stack/Compact.lean) hold for arbitrary
saved stack shapes. `runs` recovers the original value and the unchanged
tail under every full interpretation restricted to available symbols.
`compact_cost` bounds every nonnegative integer charge depending only
on the primitive, so one can count a single symbol or all dispatches.
`path` preserves the compiled cost of each retained variable access.

An intermediate product type with L leaves still has L leaves and L − 1
product nodes, by `narrow_slots` and the binary shape. A unit placeholder
takes one instruction. A pair costs seven more than its components.
A replacement therefore needs 1 + 8(L − 1) instructions. Charge each
primitive an extra 8(L − 1) for the shape of its result. `compact_budget`
proves that instructions plus these charges cannot increase. Every
surviving call keeps its charge. In particular the instruction count
cannot increase if all removed calls return a base value or unit.

The [examples](../../../Examples/CompactSupport.lean) show both limits.

* After n doublings, the shared computation alone takes 1 + 17n
  instructions. With an unavailable point in the discarded component,
  `compact` keeps all n binary calls and a projection from a pair with
  unit, for 10 + 17n instructions. Reification takes 9·2ⁿ − 8
  instructions and 2ⁿ − 1 calls.
* A dead let binds a missing primitive returning n base leaves and
  a final unit. Its body reads the older variable. The original takes
  eleven instructions. Removing the call leaves 10 + 8n instructions.
  Removing the whole binder would require changing the access path.

These are pure, total algebras. A trace that counts even a single
removed call distinguishes the programs. An optimizing compiler needs
permission to discard the observation, or an independent proof that
the discarded computation is silent, terminates and cannot fail. A
one-sided bound can preserve a resource ceiling while changing an exact
bill. Keep the literal route when the required observation includes
the original calls.

`Deep.supplied` runs the partial semantics with an actual provider on
the empty carrier. The unit input exists. The missing operation would
have to return a pair containing an element of the empty type, so
`no_extension` rules out every full algebra. The call to the available
sink lacks its base argument. The translated term returns unit directly.
The agreement proof applies `Implements.collect_eq` to this provider.

## Replay

Run `bash experiments/expressions/compact/replay.sh` in the project
shell. It includes the earlier author replay.
[Keep](../../../experiments/expressions/compact/Keep.lean) retains the
original selected code on the supported fragment. With the unavailable
point added to the discarded component it recovers the unary handler
and checks execution on arbitrary nested terms and saved tails.
Composing a projection with the incomplete pair before testing support
allows the left consumer. The right consumer exposes the missing point
and fails. Checking the pair alone would also reject it.

[Stats](../../../experiments/expressions/compact/Stats.lean) prints
depth, instructions before and after, instructions via reification
(through depth twelve) and surviving dispatches. It then separates
term preparation from compilation plus a traversal of the instruction
stream. These are single interpreted samples on prebuilt inputs with
proof arguments erased. They exclude the admission decision, execution
and proof checking. The literal control starts from the supported part
alone. Times vary with machine load and runtime sharing.

| Depth | Route | Instructions | Preparation (µs) | Compilation and traversal (µs) |
|---|---|---:|---:|---:|
| 12 | Literal control | 205 | 13 | 735 |
| 12 | Compact | 214 | 48 | 803 |
| 12 | Reify | 36856 | 22 | 176692 |
| 64 | Literal control | 1089 | 53 | 17323 |
| 64 | Compact | 1098 | 218 | 17653 |

The same probe on a dead let with a product of 64 base leaves, and
on two author recipes, gave the following samples. Original returns
the prebuilt input in an option. Its preparation column measures
that control only. The numeric field after the recipe label is zero
because the author samples have no depth parameter.

| Input | Route | Instructions | Preparation (µs) | Compilation and traversal (µs) |
|---|---|---:|---:|---:|
| Deep 64 | Original | 11 | 0.3 | 12 |
| Deep 64 | Compact | 522 | 509 | 5873 |
| Deep 64 | Reify | 1 | 11 | 1 |
| Old | Original | 11 | 2 | 92 |
| Old | Compact | 11 | 43 | 25 |
| Old | Reify | 11 | 21 | 23 |
| Dead | Original | 22 | 2 | 69 |
| Dead | Compact | 20 | 25 | 25 |
| Dead | Reify | 11 | 12 | 13 |

Reification wins on the unused deep product because it emits just
the old variable. The author measurements compile the recipes themselves.
For the supported unary recipe all three counts coincide. Adding an
unused component retains pair and projection work on the compact route.
Installing the handler changes the comparison. `same_output` proves
that `emit` on any author term produces exactly the same downstream
term through the compact and literal handlers. Timing these small inputs
cannot establish a speed advantage.

A small preparation time can hide a large traversal. Even with the
linear instruction count, assembly grew faster than that count in
this sample. The instruction theorem gives no time bound for assembly.
See [stack assembly](assembly.md) for an exact visit count and a
suffix builder tested on the same compact terms.

The final columns of the declaration probe count distinct Lean expression
objects in the imported type and value separately. For example, one run
gave 126 and 1024 for `prune_eval`, 54 and 598 for `compact_sound`,
54 and 322 for the entire family `retained`, and 57 and 21 for the
author's `replay` theorem. These are shared expression counts for
individual declarations. For comparison, the reification proof
`sound` gave 128 and 1211, and the unary client `compiled` 53 and 182. They exclude referenced bodies and auxiliary
proofs and depend on Lean's representation. The parametric theorems
apply at every depth without storing a new proof per doubling.
