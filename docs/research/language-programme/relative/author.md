# Recover the handler before entering the binder

For [#1052](https://github.com/VladimirMarko/conaled/issues/1052), I recommend
one compiler input shared by automatic and handwritten implementations.
Supply a typed recipe and show that its evaluation agrees with the request
at each admitted installation, for every seed and body. A provider can
compute this pair without proving uniqueness of normal forms.

## Where the equations matter

At `318db2b4`, paths below are in `experiments/expressions/capability`
unless qualified. In `author.forms` lines 95–116 and 180–198, `capture`
binds the first input, then the second, and concatenates the newest
variable with its predecessor. The profile offers a point and a unary tag.
`Arity.lean` adds a temporary unary primitive for the body. `Lower.lean`
interprets it during lowering, leaving only join and the profile operations.

There are two uses of unrestricted models. `Representation.recover` runs a
handler on syntax. Then `Bridge.transport` applies its law between code
and values under arbitrary fresh assignments. Restricting the handler's
law at both sites would require a lawful code algebra even after recovery.
A raw join node cannot equal its variable child (`Point.lean`’s `no_raw_right_identity`,
in namespace `MissingPoint`).

I checked a smaller change in isolation. Given any recipe, evaluating it
via `Arity.lean`'s `meaning` defines an unrestricted handler. Its law follows
from `Representation.natural_realize` and `map_unpack`, as in `installed_law`.
Pass that handler to the existing `correct` in `Lower.lean`. Rewrite the
semantic action using the installation agreement above. This works for
every scoped term and saved stack. The probe specializes the authored
action to one carrier by spelling out its two clauses. Factoring that
local action out of `makeAction` would avoid this duplication. The old
emitter reifies the implementation again, so this path promises values
and tails only.

## Two checked implementations

Require the handler to return a common value of
`body(tag(((s · s) · s) · e))` and `body(tag(s · (s · s)))`.
Here `e` is the point. The author uses right identity and associativity to
certify agreement. Either formula alone extends to arbitrary algebras.
The joint specification can fail there, even with identity body and tag.

* Right projection on Booleans is associative with left identity false.
  At true the two arguments give false and true.
* On 0, 1, 2 take 0 as two-sided identity, set 1 · 1 to 2, and use
  left projection for every other pair of nonzero elements. At 1 the
  arguments give 2 and 1.

The explicit recipe uses the right-associated triple. Its proof needs
the specification and unpacking of the unary argument. The automatic
route needs the author's preservation proof between lawful models.
The following setup is reusable across those handlers.

Let `R` be the type of raw recipes in the seed context. Evaluate the
request on `Option R × List R`. Set the point to `(none, [])`, encode
an atom `r` as `(some r, [])`, and multiply by

```text
(h, xs) · (k, ys) = (h, xs ++ (k.toList ++ ys)).
```

Quote by folding join to the left, starting at the head or the point
when absent. A leading point survives, as required when only right
identity is available. Use the seed variable as an atom. Body and tag
wrap their quoted argument in a primitive call and return that atom.
Evaluating the quotation in any lawful model preserves multiplication
by list induction, associativity and right identity. It preserves the
other operations by construction. Naturality along this evaluation
therefore proves the selected recipe correct. The carrier even admits
arbitrary raw recipes as atoms, so no canonicality is needed.

Automatic recovery produced the left-associated triple without the
trailing point. Both recipes ran through `capture`, yielding three copies
of the second input followed by blue, then three copies of the first
followed by blue. Executing the recovered version on `[red], []` and
the swap gave `10001` and `00011` respectively, with blue encoded as 1.

## Scope and evidence

This tests the small tagged profile with unrestricted unary operations.
It supplies an executable selector for executable requests. For general
equations, identifying an agreement class and proving that it has a
representative still leaves selection across all primitive indices.
A program choosing each image suffices. Compose selected images via
`SquareKit/FirstOrderInterpretation.lean`'s `translate_subst` and
`translate_compose`. To reuse semantic agreement, show the intermediate
reduct satisfies its equations. Transporting selected proof trees via
`Equation.lift` separately requires proofs of axiom images. These
extensions, arbitrary equational theories and #1046 costs were outside
the probe.

I inspected the pinned sources independently, with the shared brief
and prior coordination history. I used cached integrated imports in
the project shell. In a private directory I emitted `Project.lean` with
`python3 scripts/forms.py emit` on the pinned `author.forms`, prepended
the directory to Lake's `LEAN_PATH` and ran
`lean -j1 -EhasSorry -o M.olean M.lean` for Project, Arity, Bridge,
Lower and the scratch modules Probe and Recover in order.
`#print axioms nestedRecovered` listed `propext` and `Quot.sound`.
This was a focused Lean check, without an integrated audit, independent
source replay or an author productivity trial.
