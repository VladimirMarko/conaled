# Postcard on the project route

Use the supplied project baseline and support modules for 56403bbb.
The new files are Imprint.forms, Legacy.forms, Postcard.forms,
postcard.expected, sample.sh and this report. No change to the old files,
host libraries or tools. The project root imports all three new units and
TapeExample. Draw.forms remains the original root for the old entries.

## Reproduce

From the repository root, set `d` to the absolute directory containing the
new files, baseline and precompiled support. A new run needs a fresh
directory for emission. All temporary output can stay inside `d`.

```bash
export d="$PWD/.git/conaled/tasks/1108-tape/forms-work"
direnv exec . lake env bash -eu -c '
  export LEAN_PATH="$d:$LEAN_PATH" TMPDIR="$d" PYTHONDONTWRITEBYTECODE=1
  python3 scripts/forms-project.py emit "$d/Postcard.forms" "$d/new-translation"
  python3 scripts/forms-project.py replay "$d/Postcard.forms" "$d/new-translation"
  python3 scripts/forms-project.py inspect "$d/Postcard.forms" "$d/postcard.expected"
  python3 scripts/forms-project.py run "$d/Postcard.forms" postcard - 10 0011
'
```

The last command gives `word 001010, tape 1, saved 11`. Within the same
shell, `bash "$d/sample.sh"` exercises this command and two boundary
cases. The original entries remain runnable by replacing the run line with
e.g. `python3 scripts/forms-project.py run "$d/Draw.forms" nested - 10 0011`.

## Names and claims

For each row import the generated module. Append each listed name to the
prefix, e.g. `Projects.P_Imprint.user_imprintLaw`.

| Module | Prefix | Names |
|---|---|---|
| AuthorFile_Imprint | Projects.P_Imprint.user_ | lang, direct, code, imprint, imprintLaw, allCases, checked |
| AuthorFile_Legacy | Projects.P_Legacy.user_ | inclusion, embed, preserved, sameMeaning, sameRun, shared, twice, skip, nested, sharedComparison, twiceComparison, skipComparison, nestedComparison |
| AuthorFile_Postcard | Projects.P_Postcard.user_ | postcard, postcardRun, postcardSpec, postcardLaw |

The constructor application `Projects.P_Postcard.entry_postcard` uses
SingleDraw.readWords and SingleDraw.display. The specification uses
matchesInput with the direct evaluation at the two supplied words. The
law applies checked at singleTail and saved, including on exhaustion.

**Local law.** Imprint.forms lines 34–49 extend the original tag type with
one new case, none. Every previous symbol is wrapped in some. The new
arity is two, with one fresh slot at index zero. The direct operator
and script use the right child first, then the left, with keep true and
one slot. This uses the full source word as a constant in the body.
The supplied thenDo sequences exactly one source action and, on success,
one body action. The emitted let binds the first packet once. Failure of
either action gives the empty packet. The script can compute on an invalid
packet internally, but no result or tape then escapes. Lines 51–56 apply
then_ok to both hypotheses in execution order, then branches with the old
proof family. Match quantifies over allowed changes, agreeing stores and
pointwise related assignments. No term-specific premise enters this proof.

**Assembly and application.** Lines 1–32 name the project dependencies.
Lines 57–59 use execute for every extended term over Letter, every pair of
words, tape, typed tail and tail value. In Postcard.forms the first 30
lines wire imports. Lines 32–56 express syntax and weakening. A and B add
the outer and inner slot in turn. The label reads the inner word, takes a
bit, reads the outer slot and then the right argument. Lines 58–63 connect
the program to the runnable entry. In particular the program actually
contains the new operator and the run uses assemble.

**Embedding.** Legacy.forms lines 29–46 instantiate OperationMap, with
substitution naturality by reflexivity. Variables stay fixed and each old
node is retagged injectively by some. Children keep their indices, order
and extended scopes. Erasing that outer some at every node recovers the
original tree by structural induction on the image. Lines 62–84 use an
explicitly typed Expr.recOn and prove direct equality for every old term,
every variable type and every command assignment. In the node case both
handlers reduce to oldDirect. Two applications of function extensionality
reduce equality of their inputs to the induction hypothesis under the
combined fresh and old assignment. Lines 88–103 specialize that result
to the original two-word environment via variable evaluation, then use
both execution theorems to equate actual runs, including the tail. The
four final proofs check the named embedded terms at all inputs.

## Trial notes

I received routine coordination context for prior repository work and
the supplied instructions. I had no previous access to a solution for
this operation, the other route's submission or the private reference.
I used no external assistance. I inspected the supplied sources, local
guidance and existing dependencies. The only direct Lean probe was a
`lean -j1 -EhasSorry --stdin` import of Interface with #check on existing
Option eliminators, OperationMap.mk, Expr constructors and recursors,
Eq.refl, funext and congrArg. All new definitions and proofs are in
author files.

I set up the visible sample before the project root existed. The first
attempt reported the missing file. The new local laws compiled on the
first attempt. The substantial obstacle was naming implicit type arguments
in the embedding. Passing a template with an explicit scope to
OperationMap.mk directly failed because Lean inserted an implicit lambda
(legacy1). Restating the constructor with explicit scope parameters at
the two concrete signatures left signature metavariables unresolved
(legacy2). Quantifying the wrapper over both signatures and using their
actual projections made inference succeed (legacy3). The same technique
works for the induction principle. These wrappers and the import lists
account for much more text than the local proof. A library exposing both
operations with explicit arguments would remove this repeated work.

For iteration I emitted units, then ran `lean -j1 -EhasSorry -o` on the
generated files in dependency order with the private emitted directory
on LEAN_PATH. I reused the unchanged earlier units for the Legacy trials.
The failed inputs and diagnostics remain in legacy1 and legacy2. The
final run used the commands above with output directory final. Project
replay reported five unused-variable warnings in the original TapeExample
and no warnings in new units. The printed axioms were drawn only from
propext, Classical.choice and Quot.sound. These were project checks.
The coordinator owns the independent comparison and exhaustive audit.

The six-line entry inspection passed. All three sample checks passed.
With left 10, empty right and tape 101, the result is 10010011 with
empty remainder. Tape 10 instead exhausts in the body. Both display the
saved 11. There is no known unmet author obligation. Elapsed time was
about six minutes, roughly 13:55–14:01 UTC on 2026-12-15, including
reading, failed attempts, checks and reporting. This is a single trial.
