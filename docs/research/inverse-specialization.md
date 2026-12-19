# Inversion for a known class of groups

[#1090](https://github.com/VladimirMarko/conaled/issues/1090) under
[#1422](https://github.com/VladimirMarko/conaled/issues/1422) supplies the
algebraic trial for [#1478](https://github.com/VladimirMarko/conaled/issues/1478).
Replay with `lake build Examples.InverseSpecialization` in the development shell.

## What the caller supplies

Ask for a left inverse of the argument. In a group this determines the
answer uniquely and homomorphisms preserve it. Yet every expression using
only unit, product, structural operations and bindings denotes a fixed power.
[MissingInverse.criterion and no_finite_term](../../Examples/MissingInverse.lean)
show exactly where specialization enters. A term working on a class implies a
common positive exponent. Even among finite groups a sufficiently large cycle
defeats any fixed term. See the [original study](language-programme/inverse.md).

[InverseSpecialization](../../Examples/InverseSpecialization.lean) takes a
Lean group, including its laws. An external multiplication table still needs
an encoding, evidence matching the operations and a group proof. Nothing
infers associativity from the success of a power test. The artifact is a
natural number k. Its contract `Law G k` requires that every element raised
to k + 1 gives the unit. Right multiplication by the argument then certifies
the k-th power as the requested inverse. The one replay theorem accepts

* a caller's proof, even without an enumeration,
* `order_law`, using Lagrange's theorem with k = N − 1 for N enumerated
  elements, replacing the old N! − 1, or
* a checked number. With decidable equality, `checked` reflects the finite
  test in both directions. `found` guarantees success searching from zero
  through N − 1 because the last entry suffices.

For an external proposal replay only needs the test and its reflection.
No search history enters the program. An isomorphic relabelling transports
the same proof via `relabel`. A new multiplication requires a new proof.

## The operation edit

Both groups use Fin 4. Transport product addition on two bits and cyclic
addition respectively, so the group proofs come from the component groups.
The first table implements XOR. In the second, adding one to itself gives
two. The exponent-two certificate fails. The following counts charge one
candidate test for each attempted exponent and at most N power equalities
per test, allowing early rejection. They exclude enumeration construction,
the internal arithmetic of powering and proof elaboration.

| Table | Exponents tried | Discovery equalities at most | Independent successful check | Generated power |
| --- | --- | ---: | ---: | ---: |
| XOR | 1, 2 | 8 | 4 | 1 |
| Addition mod four | 1, 2, 3, 4 | 16 | 4 | 3 |

`xor_trial` also checks the supplied exponent four. Cubing therefore works
across the edit. With a supplied proof or the order theorem there are zero
candidate tests and zero element checks at specialization. Discovery has
at most N² power equalities plus construction of the N-entry list. These
bounds give no claim about the fastest addition chain or the best choice
when many edits are expected.

## Generated code and recurring work

[PowerProgram](../../Applications/Stack/PowerProgram.lean) instantiates
the [binary strategy](language-programme/projects/powers.md) from #1046
and #1068 in the ordinary scoped compiler. It needs two primitive names.
The evaluation lemmas require just their monoid meanings. The caller chooses
the strategy explicitly, keeping sharing visible as in #1048. At zero it
skips the argument, at one it returns it, and otherwise it binds it once.
Each halving step binds the smaller power, squares it and appends the
original argument on the right for odd powers. No reordering law is assumed.

For a scoped argument with A primitive calls, direct substitution into the
linear #1072 recipe costs 1 + k(A + 1) calls. Sharing costs one unit call at
zero and A plus the binary overhead for positive k. This overhead starts at
zero for one and adds one or two products per halving. `calls_plug` and
`calls_shared` count compiled primitive dispatches over every saved tail.
The comparison changes both substitution and powering. Exactly kA versus A
calls for positive k are attributable to the argument alone.

The test argument binds a product of two free variables and squares it
(A = 2). `size_check` uses the [exact assembly estimate](../../Applications/Stack/AssemblyCost.lean).
Each straight-line instruction runs once per execution, including structural
work. Multiply each column by the number of invocations for reuse costs.

| k | Linear calls | Shared calls | Linear instructions | Shared instructions |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 1 | 1 | 2 | 2 |
| 1 | 4 | 2 | 38 | 28 |
| 3 | 10 | 4 | 110 | 63 |
| 5 | 16 | 5 | 182 | 80 |
| 23 | 70 | 9 | 830 | 134 |

The row for five uses the order of the permutation group on three letters.
`inverse_square` proves execution returns the square of the reversed product
of inverses with all saved values intact. `distinguish` uses overlapping
swaps to reject the forward order. These costs hold for the generated
powers independently of whether a particular group admits that exponent.

Keep the existing syntax when the exponent contract is stable and this
dispatch budget fits. With an ordinary group inverse available, a direct
call after the argument costs one inverse dispatch and requires no discovery.
Its implementation cost can differ from a multiplication. A dedicated
primitive needs that interpretation and correctness evidence, and supports
uniform code even without a common exponent. No measured wall-time ranking
or automatic vocabulary change follows from these counts.
