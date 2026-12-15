# Ordinary Lean submission for the postcard

The four submission files are `Postcard.lean`, `PostcardChecks.lean`,
`PostcardMain.lean` and `postcard.expected`. Keep them beside the supplied
baseline. The report is `ordinary.md`. The other new files are local evidence
and build products.

## Reproduce

From the repository root, with the supplied modules compiled, set `work`
to the directory containing those files. The invocation uses Lean directly
and the small `Examples.ProjectEntry` interface.

```sh
work=.git/conaled/tasks/1108-tape/ordinary-work
direnv exec . lake env bash -c '
  set -e
  cd "$1"
  export LEAN_PATH=$PWD:$LEAN_PATH
  lean -j1 -EhasSorry -o Postcard.olean Postcard.lean
  lean -j1 -EhasSorry -o PostcardChecks.olean PostcardChecks.lean
  lean -j1 -EhasSorry --run PostcardMain.lean postcard - 10 0011
  for name in shared twice skip nested
  do
    lean -j1 -EhasSorry --run Manual.lean "$name" - 10 0011
  done
' bash "$work"
```

The first run printed `word 001010, tape 1, saved 11`. With the same words,
tapes `-`, `0` and `00` gave `exhausted, saved 11`, and `001` gave
`word 001010, tape -, saved 11`. The run with `10 01 010110` printed
`word 1011010001, tape 110, saved 11`. The four original selections still
ran through unchanged `Manual.lean`.

## Names and evidence

The prefix for every name here is `SingleDraw.Postcard.` unless specified.
Module `Postcard` defines the following.

* Lines 8–19 define `lang`. The symbol is `Symbol.imprint`.
  `Symbol.old` keeps the original arities and slot counts by definition.
* Lines 21–35 define `direct` and `code`, prove `imprintLaw` and dispatch
  `compatible`. This is the local law work. The body has one slot and
  the source has none. The two handlers and the call of `then_ok` put
  child 1 first, retain its word and supply it to child 0. The source
  appears once in the supplied `build` as a let binding. Reading the slot
  projects the bound packet. Both the previous local proof and the new
  one have the full `OpenFold.Local` contract over related assignments,
  changes of scope and agreeing stores.
* Lines 37–74 contain the client setup. `checked` specializes
  `SingleDraw.execute` to all terms on two variables and arbitrary tails.
  `take`, `cat`, `save`, `imprint` are smart constructors. `postcard` is the
  requested tree. `postcardRun`, `postcardSpec`, `postcardLaw` and
  `entry_postcard` use the existing endpoint, including `SingleDraw.saved`.
  `postcard.expected` lists qualified declarations, starting with the
  selected entry. Module `PostcardMain` supplies the standalone `main`.
* Lines 76–103 provide the bridge. `embed` changes just the symbol tags.
  `embed_meaning` proves equality for every variable type and command
  assignment, using the induction hypothesis at the extended assignment
  for each child. `embed_run` combines it with both execution laws to
  compare entire stack outcomes. `shared`, `twice`, `skip`, `nested`
  embed the supplied client terms.

Module `PostcardChecks` proves `postcard_result` through `checked`. For
initial draws a, b, c, let u be x followed by b. The output is u, u, c,
a, then y, with the remaining tape. Fewer than three bits gives two empty
cells. Both branches retain the given tail. The three private theorems
check failure with an ignored binding, two reads of one drawn bit with no
tape left, and all four embedded clients against their originals. The
statements preserve arbitrary stack values including on failure.

## Process and limits

I received the ordinary route, frozen reference 56403bbb, request and
protocol, and a precompiled private directory. No earlier work on this
draw extension or access to other authors' submissions or private controls.
Inherited thread coordination messages concerned other efforts. No outside
assistance beyond the supplied instructions, files, repository documentation,
dependency sources and development shell. I used Lean 4.35.0, commit
eb6cafb7290e8bd5f2937522d8d804f58f02bafc, default elaboration budgets,
one thread, no host changes, no author reader. Model deployment details
and effort configuration were not measured. Approximately three minutes
elapsed including orientation and report, with about 90 seconds from
writing the runner to finishing the first validation series. No timing
comparison was attempted.

The runner first lacked its module (`red.log`). The first complete entry
ran the visible case. Adding the embedding exposed one proof failure.
The second `rw` of recursive `Algebra.eval` failed to rewrite
(`bridge-attempt.txt`, `build2.log`). Restricting simplification to the
embedding and evaluation equations exposed both outer applications and
allowed congruence at the old operation. No change of statement or budget
was needed. The commands above and the additional input cases passed.
In the same shell, `cat PostcardChecks.lean Verification.txt | lean -j1 -EhasSorry --stdin`
printed the checked types and axioms of all ten named theorems, including
the private tests (`signature.log`). Only `propext` and `Quot.sound` appeared.
`sha256sum -c start.sha256` confirmed all supplied inputs unchanged.

The extension meets the requested ordinary obligations. The frozen
compiler contract concerns observable results and stack preservation.
It does not establish a resource bound or short-circuit machine execution
after failure. Exhaustive auditing, exact installation checks, stale
installation rejection and independent comparison belong to the
coordinator's review.
