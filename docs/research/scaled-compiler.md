# One stack program at three scales

[The shared source](../../SquareKit/Arithmetic.lean) binds `p = x*y` and
returns `p*p+x`. Select its stack program once. Supply a handler for each
primitive when running it. [The implementation](../../Applications/AD/ScaledCompiler.lean)
uses only ring operations on scalar data. Only the proof interprets a
nonzero real secant by division.

## Why the two checks are different

At a scalar slot store the pair `(x,u)` representing `x+t*u`. Literal
directions vanish, negation negates both components, and addition adds
componentwise. Multiplication returns the old product together with

    x*v + u*y + t*u*v

Expanding the product proves the update equation in any commutative ring.
Use [MeasuredStack.run_update](../../Applications/Incremental/MeasuredStack.lean)
with `rules m` to recover evaluation on the edited input through variables,
products and let. The `exact` handler omits multiplication by one.
`exact_handler` proves equality with the existing incremental handler on
every primitive, so even the chosen change agrees.

At zero *any* direction satisfies that update equation. The additional
contract of `stack_secant` asks each paired instruction to agree with
the [certified map's secant](../../Applications/AD/Secant.lean), including
its derivative at zero. The proof interprets a map between whole product
trees by unpacking pairs, applying the secant square and packing again.
The chain and pairing laws make this an interpretation of the existing
compiler. In particular a let computes its definition in the old environment
and feeds its paired result to every use in the body. The measured stack
theorem preserves an arbitrary tail and the actual instruction count.

[The client](../../Examples/ScaledCompiler.lean) discharges this local
contract for all real scales against [the independent AD target](../../Examples/ArithmeticPipeline.lean).
At zero the theorem `at_zero` gives the Fréchet derivative of the source
evaluator. The old analytic target denotes a map and has no instruction
tariff. The comparison counts its forward arithmetic after installing the
tangent handler on the same code. Real evaluation here is mathematical.
The executable examples use integers.

## Work for the shared expression

One existing term declaration serves all modes. A new term in this
vocabulary needs no derivative declaration or local proof. Installing
the vocabulary took four ring correctness cases and four analytic
comparison cases, besides the generic compiler proof. The checked handler
trace is two multiplications followed by an addition. The other 37
instructions are structural. For input (2,3) and direction (1,−1)
the old result is 38.

| Handler | Direction returned | Instructions | Scalar multiplies | Scalar additions |
| --- | ---: | ---: | ---: | ---: |
| Forward tangent | 13 | 40 | 6 | 4 |
| Exact edit, also existing incremental code | 1 | 40 | 8 | 6 |
| General step at 2 | −9 | 40 | 10 | 6 |

Counts include primal arithmetic. Each multiplication uses one primal
multiply and two linear multiplies with one addition. Exact mode adds a
multiply and an addition, and general mode adds another multiply.
The final addition costs two scalar additions. These are expression
counts excluding packing, mode dispatch, stack movement and integer bit
complexity. Select the endpoint constructor explicitly. Passing zero to
the general handler does not simplify its code.

The exact edit keeps the inner product at six. Reversing the edit
restores 38. At (1,1) the tangent contributions for (2,−3) cancel.
After resetting the first coordinate of (2,±3) to zero both first
observations coincide, yet the next edit (1,1) gives 17 or 5. Retain
the updated input or equivalent information. This run recomputes the
primal and claims no reuse of the prior stack or ownership of its slots.
See [the replay comparison](independent-composition.md).

## Two rejection tests

Adding absolute value to the analytic target would require a continuous
linear map witnessing its derivative at zero. The client proves that
goal impossible, even if an exact finite handler is available. For
square at scale two, first-order correctness holds but the
[vertical iteration law](../../Examples/ScaledChange.lean) fails. A
compiler that iterates this rule needs a separate contract for the two
scales. Use the shared installation for first-order arithmetic only.
