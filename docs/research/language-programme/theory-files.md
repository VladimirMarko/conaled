# Author a finite language in a file

From the root in the project shell, use Bash to run the
[signals file](../../../experiments/theory-files/signals.theory).

```bash
lake build Examples.TheoryAdmission
theory() { lake env lean --run scripts/Theory.lean "$@"; }
file=experiments/theory-files/signals.theory
theory "$file" run gold blink 0 2
theory "$file" compare first blink 0 2
out=$(mktemp -d)
theory "$file" emit lamps blink > "$out/Positive.lean"
theory "$file" refute strict blink 0 2 > "$out/Negative.lean"
lake env lean -EhasSorry "$out/Positive.lean"
lake env lean -EhasSorry "$out/Negative.lean"
```

The program blinks three times. Gold shows 1 and blue shows 2. The
author of the file decides that 1 and 2 both indicate a lit lamp.
The two operations agree at that observation. They fail under the
identity observation. Try `compare strict blink 0 2` for a failing
command with both the primitive check and a concrete client.

## Write another file

Use one declaration per line, LF line endings, spaces between words
and optional blank lines. Identifiers start with an ASCII letter and
continue with letters, decimal digits or underscores. Choose fresh names
within each group of declarations. See the [reader](../../../Examples/TheorySource.lean).

1. Give `size N` for a positive integer N. The single base type has values
   0 through N − 1. Use zero or more `op NAME ARITY` lines with arities
   0, 1 or 2. Each operation returns a base value.
2. Give `limit` followed by N numbers between 0 and N inclusive. At state
   x both the supplied choice v and the selected answer must be strictly
   below entry x. Zero allows no input at that state.
3. Each `model NAME` takes one line per operation in declaration order.
   Write the operation name and its table of base values. A constant needs
   one value. A unary operation needs N. For binary operations list
   N × N outputs with the second argument changing fastest.
4. Write `observe NAME` followed by N natural labels. Values are related
   when their labels agree. Give `compare EDGE LEFT RIGHT OBSERVATION`
   using previously declared models and an observation. Use
   `via NEW FIRST SECOND` to compose routes with the same named
   observation and matching middle model. A declared comparison is a
   proposal. Other proposals can still be checked if it fails.
5. Start a body with `program NAME`. Use zero or more `let NAME EXPR`
   lines, then `return EXPR`. Expressions are variables, constants,
   `OP:VAR` or `OP:VAR:VAR`. Initially x is the state and v is the
   independent choice. Let introduces a name after its expression is
   read. Newest variables shadow older variables and bare constants.
6. Use `subst NEW PROGRAM EXPR EXPR` to replace x and v simultaneously
   in a previous program. Both expressions see the initial x and v.
   The result is another program under the original limits. Check it
   again. A substitution need not preserve the input domain.

## Check a request

After the file name, use `run MODEL PROGRAM X V` for one compiled
selection. Use `compare EDGE PROGRAM X V` for a sample and a report of
all local laws and endpoint range checks. A failed local law can coexist
with a successful sample. The command fails if any required check fails.
Use `emit EDGE PROGRAM` to propose a proof, or `refute EDGE PROGRAM X V`
to propose a refutation from two legal, distinguishable answers. Each
requires separate Lean checking as above. Save output to a file so that
Lean can resolve the embedded path. Replaying after moving the source
requires updating that path. Check the file name, route and program.

For a legal selection at every intermediate model or a check that
substitution carries legal inputs to legal inputs, use the separate
[admission commands](admission.md).

## What survives a change of model?

The [file experiment](https://github.com/VladimirMarko/conaled/issues/924)
uses two distinct contracts.

* For **every typed open term** returning a base value from two inputs,
  related inputs give related results. This includes inputs outside the
  limits. It suffices to check every primitive on every pair of related
  arguments. The [converse](../../../Examples/TheoryClients.lean) holds
  here too. Use the two free variables to test any binary primitive,
  one for a unary primitive and unit for a constant. Fill unused slots
  with zero. This argument needs the unrestricted input quantifier.
* For **the requested program**, every legal input gives a legal selection
  at each endpoint. The first contract also compares two separately
  legal inputs with equal labels in corresponding slots. The two limits
  can differ. If all limits are zero, the range claim is vacuous.

[The implementation](../../../Examples/FiniteTheory.lean) uses the
existing intrinsically typed first-order language, simultaneous
substitution and stack compiler. [The comparison theorem](../../../SquareKit/FirstOrderComparison.lean)
recovers ordinary evaluation on both sides of the relational compiler
by converting between its left product representation and ordinary
product values. It works with arbitrary base relations. For equality
of labels the same input can serve as a middle representative, so
comparisons with the same observation compose. This does not supply
witnesses for arbitrary relational composition.

[The replay](../../../Examples/TheoryReplay.lean) keeps every edge
obligation. A middle model may give an illegal answer. The checked
[route counterexample](../../../experiments/theory-files/Counterexample.lean)
uses answers 0, 1 and 0 with limit 1 and labels identifying 0 and 1.
Both legs respect the labels. The overall request succeeds while the
first leg alone fails its endpoint requirement.

The certificate embeds the text and checks equality with the named file
read by Lean. Its indices fix the text, route and program. The route in
that text fixes the observation. The kernel checks the result of the
defined reader and the finite decisions using `decide +kernel`. The
proof term can be replaced. The [factored proof](../../../experiments/theory-files/Factor.lean)
does this for a binary operation. The path, file reading, author intent,
agreement of the grammar with a separate specification, diagnostic
comments and CLI execution remain outside the theorem. The reader
checks row lengths, order and ranges. Direct Lean models also admit
sparse tables, with zero as the fallback. Read the proof and its
indices before replaying any edited Lean file. The [test suite](../../../scripts/test-theory.py)
changes the request and the underlying file independently.

## Comparison with direct authoring

In the [direct client](../../../Examples/TheoryClients.lean) a signature
is a list of symbols. An application needs membership evidence. The
author builds two nested typed lets with explicit variable positions,
gives tables as lists of finite elements and constructs a query. The
client proves that gold's blink and flash agree on light for every
input but return 1 and 2 at (0,2). Try both with `run gold` in the
file. The file author gives three operation declarations, three models,
two label vectors and four comparison declarations. The reader supplies
membership, arities, variable positions, capture avoidance and proof
requests. The direct model constructor shares a parameter for turning
a lamp on. The file repeats tables even for identical models.

A local Lean 4.35.0 sample with `-EhasSorry -j1 -Dprofiler=true`
attributed 87.6 ms of type checking to the direct client before adding
the contract investigator's two general theorems, and 8.97 s to the
single file replay of `emit first blink`. The former checks several
hand-built examples with no file parsing. The latter checks the actual
file and one edge. This measures different work. The
[conversion control](../dependent-elaboration-cases.md#replaying-a-file-through-an-indexed-certificate-924)
explains why the theorem retains the indexed certificate.

Compared with [#913](named-choices.md), the models and vocabulary now
come from the file. That costs generality in other directions. The
[unbounded input](uniform.md) is gone, the prefix limits are tables,
and the fragment supports only two free variables and a single result.
[#906](cursor.md) has different queue representations and real
index transport. Here the interpretations share a carrier.
[The weaving trial](held-out.md) permits a new family of results and
host-defined interpretations. Here the author need only edit data but
cannot define a new binding rule, carrier constructor or preservation
judgment. The existing core handled the supported terms. Nothing in
this trial requires a primitive concept of model.

## Independent trial and decision

We froze the eight source, command, test and guide files at
`236a2e73` before assigning the [shared brief](theory-trial/brief.md).
All three investigators completed their initial reports separately.
The reports below preserve the findings at the freeze. Paths, theorem
names and reproduction instructions are adjusted for publication. The
trial used fresh contexts with a shared worked example and repository.
Model diversity, complete independence, token costs and a general
productivity advantage are unknown.

* The [author](theory-trial/author.md) chose library lending, recorded
  [intent](../../../experiments/theory-files/intent.md) and supplied a
  [new file](../../../experiments/theory-files/extension.theory) on
  the first attempt. Changing one bound afterwards showed that a sample
  can hide an illegal result behind matching labels. We added per-sample
  legality and a failing input for each failed range. The syntax,
  semantic modules and admission rules stayed fixed.
* The [contract investigator](theory-trial/contract.md) proved the
  converse and the separate-input consequence above. The route example
  and the borrower's swap distinguish rechecking a program from proving
  that substitution maps legal environments to legal environments.
* The [alternative](theory-trial/alternative.md) checks both tables
  against one operation on labels. Testing corresponding entries alone
  is insufficient. In [the control](../../../experiments/theory-files/rows.theory)
  B compared to itself distinguishes two inputs with the same label.

Reproduce the three controls after the setup above.

```bash
loan=experiments/theory-files/extension.theory
theory "$loan" compare supply loan 1 1
theory "$loan" emit supply swapped > "$out/Swapped.lean"
lake env lean -EhasSorry "$out/Swapped.lean"
lake env lean -EhasSorry experiments/theory-files/Counterexample.lean
lake env lean -EhasSorry experiments/theory-files/Factor.lean
```

**Keep the file interface as a bounded experiment.** Use the explicit
[domain and intermediate checks](admission.md)
when an author needs a legal pipeline. Then try
[different carriers and relations](https://github.com/VladimirMarko/conaled/issues/928)
to challenge the restriction to shared labels. Independently
[test the factored check](https://github.com/VladimirMarko/conaled/issues/927)
at larger sizes and keep the original fallback. For N elements a binary
law can consider N⁴ tuples. A proposed operation on labels needs two
checks per concrete argument pair. The trial established no timing win.
