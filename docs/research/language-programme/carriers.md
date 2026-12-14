# One proof for intervals and two queue implementations

**An ordinary export of `Type` sufficed.** In the
[authored program](../../../experiments/expressions/abstract.forms),
`common` has parameters for three types, two interpretations, a
relation and its preservation proof. Its body precedes the arithmetic
and queue imports. Both applications reuse the same proof. The
[translator](../../../scripts/forms.py) is unchanged.

## What the author generalized

The [earlier proof](../../../experiments/expressions/parameters.forms)
already quantified over the interpretations. Replace its fixed
`Expr`, `Box` and `Rational` by parameters T, B and X. For a term
of type T the two meanings are functions B → B and X → X. Their
relationship may be any predicate on B and X. The author must supply
evidence that **every** term takes related inputs to related outputs.

Suppose p and q have equal meanings on X. Given related b and x,
the two B outputs are both related to q's answer at x. The proof
uses preservation twice and equality substitution once. It needs
neither an inverse to the representation nor a unique X for each B.

`Small` in the [library](../../../Examples/ExpressionLibrary.lean)
is an abbreviation for Lean's `Type 0`. It has type `Type 1`, so
the expression language cannot use it as an element of itself.
There are no level parameters in this client. It also fixes unary
endomorphisms and a proposition-valued relation. This does not
cover arbitrary dependent input and output families.

## Three applications

| Terms | Implementation | Meaning | Relation |
|---|---|---|---|
| Unary arithmetic | Compiled interval calculation | Rational arithmetic | The interval contains the point |
| FIFO edits | Compiled symmetric lists | Logical lists | Layout invariant and decoding to the list |
| Same edits | Compiled lists | Logical lists | Equality |

The first application retains [cancellation](expressions.md). The
same unit box contains both 0 and 1. The images of x + −x and zero
differ on the box even though their values agree at every rational.

For the other two, enqueue red, enqueue blue and delete. Compare
with enqueue red, delete and enqueue blue. The first insertion ensures
there is an item to remove. Moving the deletion past the second
insertion preserves the logical list for every initial list and any
common suffix of edits. Starting empty gives

| Representation | Delete last | Delete before blue |
|---|---|---|
| Symmetric pair | ([blue], []) | ([], [blue]) |
| List | [blue] | [blue] |

The [queue adapters](../../../Examples/QueueLibrary.lean) apply the
existing [categorical compiler](../../../Applications/Sequences/AbstractFIFOSyntax.lean)
and [simulations](../../../Applications/Sequences/AbstractFIFO.lean).
`slide` proves the source equality by cases on the initial list.
The file builds both edit sequences. Its applications differ in the
implementation type, run function, relation and preservation proof.
The [direct Lean control](../../../experiments/expressions/Carriers.lean)
gives the exact states and separately checks the nonfunctional
interval relation.

## Replay

From the project shell at the root,

```bash
lake build Examples.ExpressionLibrary
d=experiments/expressions
scratch=$(mktemp -d)
python3 scripts/forms.py emit "$d/abstract.forms" > "$scratch/Abstract.lean"
python3 scripts/forms.py replay "$d/abstract.forms" "$scratch/Abstract.lean" --explicit
lake env lean -EhasSorry -j1 "$d/Carriers.lean"
python3 scripts/test-forms.py
```

The proof of `common` reports no axiom dependencies. The concrete
interval application reports `propext`, `Classical.choice` and
`Quot.sound`. The layout application reports `propext` and `Quot.sound`,
the list application only `propext`. Dependencies describe the checked
declarations. They do not characterize the operations used or prove
that the emitter preserved an independent source meaning.

## What abstraction buys

Try `(use Small Number) (def leak ((B Small) (b B)) Number b)`.
Lean rejects the attempted numerical projection. It also rejects that
conversion for Layout, whose projections are lists. A client can
explicitly request a function from B to Number. The same apparent
conversion at the concrete Point type still inserts `Fin.val`.
Abstract type checking makes the generic proof independent of that
concrete operation. Enforcing a whitelist on arbitrary concrete
elaborations is a separate question for #965. Omitting the layout
simulation, substituting the list simulation or claiming the layouts
coincide also fails.

The earlier author file (1,284 bytes) and the earlier direct control
remain unchanged. The new file (2,296 bytes) emits 13,535 bytes of Lean.
It adds three type arguments, changes the interval call, constructs two
edit sequences and instantiates the same proof twice more. The direct
control is 1,856 bytes with extra concrete observations. The queue setup
took 55 Lean lines with 19 public declarations and two private helpers.
These count different obligations. The new library still supplies all
primitive operations, compiler interfaces and the proof of the queue law.

Keep types and dependent application available. This test required
no additional binding or inference mechanism. Next ask whether authors
can construct new models and operation images themselves (#964), and
whether the visible argument choices survive independent checking.
