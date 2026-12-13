# A named program with dependent choices

[Experiment #913](https://github.com/VladimirMarko/conaled/issues/913)
lets an author give each new input a range computed from earlier names.
Run a program, see the resolved references, then check the exact command
arguments and all the admitted values in Lean.

In the development shell, from the repository root, run

```sh
lake build Examples.NamedChoices
evidence=$(mktemp)
lake env lean --run scripts/NamedChoices.lean input n 2 \
  let k double:n take x succ:k 1 return succ:k x > "$evidence"
cat "$evidence"
lake env lean -EhasSorry --stdin < "$evidence"
python3 scripts/test-named-choices.py
```

Doubling gives 4, so x may be any number from 0 through 4. The caller
supplied 1. The checked trace records `[("x", 5, 1)]` and the result has
size 5 and value 1. In the printed explanation, `$0` names the nearest
binder, `$1` the one outside it. The numbers on the slot lines count just
the `take` declarations in source order.

## Edit the program

* Start with `input NAME NAT`. Use letters followed by letters, digits or
  underscores for names, and decimal naturals for values. Names are
  case sensitive. Each argument is one token.
* `let NAME TERM` computes a local value. `take NAME BOUND TERM` admits
  TERM when it is strictly below BOUND. Both introduce a new name after
  resolving their arguments. Reusing a name shadows it. Earlier terms keep
  their original references.
* Finish with `return BOUND TERM`. Both arguments are expressions. Return
  performs the same range check as take.
* An expression is a name or number, `succ:X`, `double:X`, or
  `mux:F:LOW:HIGH`. The operands are names or numbers. Mux picks LOW when
  F is zero and HIGH otherwise. Give a subexpression a name to nest it.

To compute a choice, run

```sh
lake env lean --run scripts/NamedChoices.lean input n 2 \
  take x n succ:0 take y succ:x x return 2 y
```

The program chooses 1 for x. It uses x in both the bound and the value
of y. Both slots and the result are 1 in a fiber of size 2. Change just
the input to 1. The first slot fails at token 7 even though the later
checks would accept those same values.

The [four-stage example](guarded-choices.md) uses right = 0 and left = 1.
Give the first and second different choices. This disables the third left
choice. To extend the three-stage program, insert just `take d mux:c:1:2 0`
before return.

```sh
lake env lean --run scripts/NamedChoices.lean input n 1 \
  take a mux:n:1:2 1 take b mux:a:1:2 0 \
  let off mux:b:2:1 let on mux:b:1:2 take c mux:a:off:on 0 \
  take d mux:c:1:2 0 return succ:n mux:a:0:n
```

The last two slots each have size 1, and the final value is 1 in a
fiber of size 2. Change the supplied c to 1 and it fails, even though
return ignores c. Change the input to 0 instead and the first slot fails.
The [tests](../../../scripts/test-named-choices.py) also exercise shadowing,
a missing value and altered proofs. The [Lean examples](../../../Examples/NamedChoices.lean)
reject a forward reference, an unknown name, an empty range and a value
equal to the bound.

## What the checker establishes

`parse` resolves references to scoped first-order variables. The host
sequences the binders and handles errors. Each expression runs through
the existing categorical compiler and typed stack machine. The driver
parses the whole program before executing any of it. A malformed later
expression can therefore precede an earlier range error. Once parsing
succeeds, execution reports the first failed bound and emits no certificate.

`machine_eq` derives expression correctness from the stack theorem.
`replay` replaces machine execution by evaluation in the checker.
`admission` equates successful execution with a derivation for **all**
token lists and answers. At each take, the derivation extends the
[display](../../../SquareKit/FirstOrderDisplay.lean) with the computed
bound and an actual proof of membership. A let adds its prescribed
result with its successor as a sufficient bound. `selection` extracts the
final member of `Fin` from a successful execution.

The [driver](../../../scripts/NamedChoices.lean) emits one instance for
the supplied tokens. Review the arguments of `execute` and the expected
trace before accepting the file. Comments explain the addresses and
can be edited without changing the proof. The theorem checks the token
list printed in the file. It cannot establish that those were the
arguments received by a particular process. The parser defines the
meaning of the tokens. For an independent reading inspect `parseBody`,
`expression`, `atom` and the resolved addresses. A parser bug could give
the same wrong reading during replay. The theorem concerns the modeled
stack machine, with Lean's kernel and the imported definitions in the
trust boundary. The axiom inventory for admission includes `propext`,
`Classical.choice` and `Quot.sound`.

**Decision.** Keep this as an executable author experiment. The next
author should try to explain a failed bound using the printed addresses
and replace a supplied value with a computation. Observe whether the
author can predict which earlier choices are still legal. The next
semantic question is whether an entire family of inputs can be admitted
by one proof when the individual values are unknown. A single successful
replay establishes only the concrete instance.
