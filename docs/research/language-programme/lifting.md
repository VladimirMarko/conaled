# Induction, interpretation and a change of binding language

Keep the [two explicit proof helpers](../../../experiments/expressions/lifting/Lifting.lean)
as optional examples. An author working entirely in the project
language used neither and still proved the open laws and transported
existing terms. The author with the helpers reused an entire proof
by changing an import name, but supplied a new operation lemma in
Lean. For a library change I would first test a way to write that
lemma with less effort. No change to source semantics is required here.

## What to try

* For an operation algebra, use [meaningOf](../../../Examples/BindingLibrary.lean).
  For an induction hypothesis that works under a binder, quantify
  over the variable type and all assignments. Each child gets its own
  type, even the children introducing zero slots. The
  [plain project](../../../experiments/expressions/lifting/plain/Regs.forms)
  passes the partially applied recursor to a typed consumer to expose
  the implicit arguments. The specification also uses this technique.
* For related assignments, [structural and extend_related](../../../experiments/expressions/lifting/Lifting.lean)
  expose the arguments directly. Given a relation between two carriers,
  extend any pointwise related pair by two pointwise related functions
  on the same finite set. Sum elimination handles fresh and old variables.
  The [client](../../../experiments/expressions/lifting/helped/Proof.forms)
  proves the child hypothesis that the operation lemma needs. Its relation
  is equality on naturals. The earlier [Peel project](../../../experiments/expressions/fresh/initial/Peel.forms)
  already relates words to suffix functions. Its [adaptation](../../../experiments/expressions/lifting/revise.py)
  uses `extend_related` with that relation, the graph of prefixing a
  word to each suffix. A fresh author trial where neither side
  determines the other remains open.
* For computation inspecting both immediate subterms and child results,
  see [computeRaw](../../../experiments/expressions/lifting/Compute.lean).
  On the pinned compiler, adding a data definition for the plain
  specification failed with a missing LCNF signature for `Expr.recOn`.
  The same application worked inside a proposition. After the trials
  we implemented the recursion by pattern matching and proved
  `compute_eq` for any small result family indexed by the variable
  type. The [same two branches](../../../experiments/expressions/lifting/plain/Calculate.forms)
  now compute 11 on the nested example.
  [calculate_eq](../../../experiments/expressions/lifting/plain/Execution.lean)
  connects this new function to the executable algebra for all terms and
  valuations. This control measures a compiler limitation separately
  from the inconvenience of supplying the motive. The compiler itself
  remains outside this proof.

## Comparison

Before the [new request](../../../experiments/expressions/lifting/request.md)
the coordinator tested the helpers on the [earlier independent work](fresh/README.md).
The first induction wrapper used an operation alias that blocked a
rewrite. Stating the branches with the original constructors fixed it.
The frozen helper costs 850 bytes. The
[mechanical adaptation](../../../experiments/expressions/lifting/revise.py)
keeps the original declarations available separately. It replaces
the project proof of structural induction and the local extension
lemma and changes the direct induction in Lean. Unused aliases in
the earlier project remain charged. The new project saves 571 bytes
on the initial sources before charging the helper. Ordinary Lean
grows by 87 bytes. Replaying the same adaptation on the extension
checks the installed original and added entries.

A separate setter provided the task after the helper freeze, then
the [change](../../../experiments/expressions/lifting/change.md) and
[probe values](../../../experiments/expressions/lifting/probes.md) under
separate seals. Three agents worked in separate directories from
7c924d5c. All had the starter, library sources, an unrelated example,
the entry tools and their assigned instructions. Only one received
Lifting. We archived all three first answers before disclosing the
change and verified the amended submissions before opening the probes.
No solution hints or other submissions were provided. Authors retained
their own work. This is a single comparison per route, with differing
designs and overlapping work on the host. All three used Lean 4.35.0
with no trial time cap. Exact model versions and runtime settings
are unavailable for all three authors in the trial records.

Elapsed seconds from opening each request include editing, checking
and failed attempts. Initial entry means the installed theorem and main
in Lean or the first passing entry inspection in a project. The last
column times the first proof of preservation for arbitrary old terms.

| Route | Open | Entry | Revised open | Quote entry | Preservation |
|---|---:|---:|---:|---:|---:|
| [Lean](../../../experiments/expressions/lifting/lean/Law.lean) | 37 | 64 | 23 | 48 | 31 |
| [Project with helpers](../../../experiments/expressions/lifting/helped/Open.forms) | 84 | 138 | 35 | 94 | 53 |
| [Plain project](../../../experiments/expressions/lifting/plain/Quote.forms) | 170 | 198 | 78 | 99 | 153 |

The assisted project used 1,841 bytes of proof and 2,839 of client
source plus 3,008 of Lean for the initial operations, clauses and
term constructors. For the revision it needed another 5,574 bytes of
Lean for Revised and Quoting. Open is exactly Proof with Registers
replaced by Revised. The plain project used 8,695 bytes for Regs,
11,751 for Quote and 4,084 for Transport without extra Lean.
Ordinary Lean used 2,732 bytes for Law and Main and 4,059 for Quotes,
QuoteEntry and Embed. These UTF-8 counts cover the named files only.
Controls, separate checks, additional clients, scaffolding, imports
outside those files and generated output are excluded. In particular
the ordinary translated entry is in the separate Replay file.

The ordinary author encountered numeral inference at dependent arities,
rewriting before function extensionality and an empty branch. The
assisted author needed an explicit finite elimination motive and
reflexivity for equal empty functions. The plain author tried a missing
`Bool.cond` before finding `cond`, then had to expose branch types and
abstract over child projections. In the revision, using the signature's
symbol type in place of its reduction to Bool allowed inference of
the operation map. These are distinct from the mathematical work of
relating multiplication to repeated addition and proving that the
source agreement supplies the correct slots to each body.

## Observations and migration

With input lengths x and y, the original client returns a word of
2x + 2⌊x/2⌋ + 3y ones. Exchanging the two outer slots gives exactly
the same answer iff x equals 0 or 3. The two examples in the request
therefore miss the fault for every y. The revised client produces
5x + 4y + 6 + 2(y mod 2) + ⌊y/2⌋ ones. The two receiving children
extend the original context independently. The attempted reference
to a slot in a sibling in BadSibling fails type checking.

[ArithmeticCheck](../../../experiments/expressions/lifting/ArithmeticCheck.lean)
derives both formulas and the exact blindness criterion. Each route's
Agreement and Transfer modules link its actual installed computations
to these expressions, including a deliberately exchanged computation
for the original. The [probe generator](../../../experiments/expressions/lifting/probes.py)
also exercises parsing, execution and display for repeated zeros and
ones on the nine rows. There are 13 observations per input including
the separate rebuilt assisted entry, for 234 checked results. A finite
probe establishes neither general parser correctness nor compiler
correctness.

All three transports require the old arities, scope sizes and
interpretation of the original operations to be retained. The two
[direct](../../../experiments/expressions/lifting/lean/Embed.lean)
[embeddings](../../../experiments/expressions/lifting/helped/Quoting.lean)
map existing nodes recursively. The
[third](../../../experiments/expressions/lifting/plain/Transport.forms)
sends the original Boolean tags through Option.some, proves naturality
for substitution and uses the existing OperationMap action. It applies
the old algebra to extensionally equal child meanings. As with the
[tagged sum](projects/extension.md), the old tags retain their child
types by reduction. The operation map supplies the syntax transport.
Preservation still depends on the chosen actions. The
[assisted evidence](../../../experiments/expressions/lifting/helped/Evidence.lean)
separately compares a fresh construction of the old client in the
extended language with the transported original. Reconstructing just
that term would leave arbitrary old syntax untested.

## Replay

From the project root run

```sh
bash experiments/expressions/lifting/replay.sh
```

The first directory contains adapted copies of the earlier work. The
Authors directory contains the three submissions and their checks.
The ordinary original and revised main functions live in independent
import graphs. For the optional compiler diagnostic, pass the printed
Authors directory to `bash experiments/expressions/lifting/diagnose.sh`.
The probe reports a successful compilation if support has changed.
