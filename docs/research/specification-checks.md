# What does the specification rule out?

[#1338](https://github.com/VladimirMarko/conaled/issues/1338) adds a check
before [calculating operand order](language-programme/projects/words.md).
An author can supply a consistent, executable and unambiguous contract
for the wrong operation. Ask what **every** permitted result lets the
consumer do. Also ask whether there is a permitted result whenever
one is promised.

[Promises](../../experiments/expressions/adequacy/Promises.lean) separates
three judgments on an input domain.

* `Covered` requires an answer for each admitted input. A domain witness
  matters separately. A consistent example at one input would still leave
  coverage at all other inputs open.
* `Ensures` checks an independent requirement on every allowed answer.
  A forbidden result refutes the requirement even if a particular program
  avoids that result.
* `Implements` takes a supplied function. Composition with `Ensures`
  gives correctness for the reader. The function also witnesses coverage
  of the original relation. No extractor obtains an effective choice from
  a proposition asserting existence. Check uniqueness only when requested.

## A partial contract for words

[Orders](../../experiments/expressions/adequacy/Orders.lean) admits three
binary fields whose total length fits a supplied capacity. There is no
promise outside that domain. The specification constrains the output by
its image in every factor window. Independently, the reader uses known
lengths to recover z from the front, x from the next field and y from
the remainder. This reader can be written without knowing any window,
primitive orientation or stack layout.

The source expression gives a computable witness. `reflect` uses the
projection law and joint separation of all windows to prove that any
answer equals the evaluated word. Cutting and rejoining the three fields
proves `fields_iff` independently. Thus every allowed answer passes the
reader and conserves total length. `unique_order` checks the stronger
promise of exactly one answer for every fitting packet.

| Change | What still holds | What fails |
|---|---|---|
| Admit no input | Coverage and reader implication hold vacuously | No domain witness |
| Allow no answer | Reader implication still holds | Even x=0, y=1, z empty at capacity two has no answer |
| Require only length | Coverage by the original function | Both 01 and 10 allowed on that packet |
| Exchange x and y in the source and window contract together | All attached window equations, compilation by any of the providers, length and a unique answer by reflection | The first x bit is 1 instead of 0 |

This last example checks a real compiler square via `projected` and the
opposite provider. Every window can certify the wrong convention when
both sides use it. One bit at offset zero on the given packet suffices
to refute it. No shorter packet exposes that exchange because at least
one of x and y must then be empty. One probe cannot establish correctness
for arbitrary programs.

Forgetting order maps a relation to its direct image under length.
`forget` transports an implication to both images. `lost` shows the
reverse inference fails. Every length offered by the exchanged contract
is also offered by a field-correct answer, even on the counterexample.
This gives a concrete preservation boundary for
[#200](https://github.com/VladimirMarko/conaled/issues/200) and
[#288](https://github.com/VladimirMarko/conaled/issues/288).

## A promise about every requested prefix

[Delivery](../../experiments/expressions/adequacy/Delivery.lean) permits
a length-n answer when a finite delivery reaches it, hiding the residual
state and elapsed pulls. The reference is an independently supplied
coalgebra. Determinism makes equal-length deliveries agree. By
`exact_iff`, productivity plus conditional accuracy is equivalent to
deliverability of the reference prefix at every length. Coverage here
is precisely productivity. A producer that filters out every event
passes conditional accuracy. `starvation` rules out even one delivered
item by induction on evaluation evidence. No timeout establishes this.

The guarded and delayed producers both deliver every reference prefix.
For the counter starting at zero the reader also has a separate formula,
the interval from zero up to n exclusive. The two schedules take n and
2n pulls to finish that prefix. Determinism of elapsed cost for a fixed
producer follows from `Delivers.unique`. Already the first positive
request separates the two if the consumer demands the same cost.

## Replay and limits

Run `bash experiments/expressions/adequacy/replay.sh` in the development
shell. It rebuilds the word project and prints both CLI reports. For
one report, use the first evidence directory and run from the repo root

```bash
base=$(sed -n '1s/^Evidence in //p' "$out/words.log")
lake env bash -c 'cd "$1" && LEAN_PATH="$1:$2:$LEAN_PATH" lean --run Inspect.lean "$3"' _ "$out" "$base" words
```

Set `out` to that directory first. Replace `words` with `streams` for
the other report. [Inspect](../../experiments/expressions/adequacy/Inspect.lean)
selects fixed theorem-backed cases. Its labels are handwritten. There is
no decision procedure here for new specifications.

The [Python oracle](../../experiments/expressions/adequacy/oracle.py)
imports no project code. It exhausts the 31 fitting packets at capacity
two, checks field slices and counts two order failures. It simulates
immediate and alternating clocks for lengths zero through five. It checks
the printed data against the formula and prices, without executing the
Lean producers. The short oracle (55 lines) requires a separate input
inventory, parser and two simulations. The Lean side uses 219 lines
across the three law files plus 70 for the CLI and specializations,
including comments and whitespace. It reuses the existing window and
delivery libraries. These counts describe different obligations and
coverage. They give no author productivity estimate.

Human judgment still selects field order, domain, start, clock and
observations. The oracle shares those choices. As in the
[authoring trials](https://github.com/VladimirMarko/conaled/issues/117)
and [role checks](https://github.com/VladimirMarko/conaled/issues/1322),
a successful submission cannot establish that these were the intended
requirements.
