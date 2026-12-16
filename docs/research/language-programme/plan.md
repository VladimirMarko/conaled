# Which named program does this execution use?

The [named reader](named/README.md) accepts a replacement that changes
only the second inferred index of a concatenation. Both branches still
use the intended child constants. The new index names a different,
convertible source expression. The sample still yields 84, and a proof
about the resulting tree still passes. Comparing the complete application
detects the change.

Keep [ordinary compilation](family.md) available. Use shared
derivations to reason about the installed tree. Add the record comparison
when selection itself is observable. Neither establishes the provenance
of the executable.

## From a selection to the installed result

1. [Realizes](../../../experiments/expressions/plan/Realization.lean)
   interprets a finite derivation of a scoped node. A use must find a
   body at exactly the requested depth. The first matching name determines
   that body. The relation can be empty, for instance at a missing
   reference. Induction proves uniqueness of the result for any two
   derivations. This needs neither a termination test nor proof of
   totality on arbitrary tables.
2. [Derive](../../../experiments/expressions/plan/Derive.lean) emits
   one theorem per selected row about **the actual link's tree**.
   A repeated child uses the same theorem twice. The final theorem
   realizes the selected root. The graph is shared in the declarations.
   Evaluating the tree or listing its paths can still take exponential
   work.
3. [Checked](../../../experiments/expressions/plan/Checked.lean) checks
   the source reconstructed from captured characters, including the
   correspondence of authored declarations and supplier uses.
   [Bindings](../../../experiments/expressions/plan/Bindings.lean)
   uses the same combined lookup for the written expressions, the
   emitted links, the chosen projection, plan and law specialization.
   [Spelling](../../../experiments/expressions/plan/Spelling.lean)
   rebuilds expected immediate applications from the nodes. The
   structural expression comparison implies equality of the captured
   values. It retains argument order, repeated uses and inferred indices,
   including the indices of inline subexpressions.
4. [Client](../../../experiments/expressions/plan/Client.lean) checks
   that each listed row has an authored definition. For **any** tree
   derived for the root it proves that the actual installed run returns
   that tree's interpretation and the original stack tail. The inputs
   and tail are arbitrary. Uniqueness identifies the derived tree with
   the installed one, so the proof can use the existing execution law.
   The handler remains the quoted author action.

The source-to-row selector itself runs on the host. The client proves
the facts about its result above. In particular the theorem alone does
not say that the list is minimal, unique as a presentation, or exactly
the list produced by the selector. A trial reducing the whole selector
inside Lean hit the kernel recursion limit, including when checking the
intermediate program table with its embedded interface parser. I stopped
a separate conversion attempt after its resident set exceeded 12 GB.
Checking local applications and shared derivations avoided both obstacles.
The character quotation uses blocks of 128 to keep the individual list
expressions shallow. The resulting source is proof-only data. Attempting
to generate executable code for it triggered a compiler panic like
[#1157](https://github.com/VladimirMarko/conaled/issues/1157).

## Replaying identity

[Approved](../../../experiments/expressions/plan/Approved.lean)
imports the supplier of the installed law separately and quotes a finite
set of declaration records. [Fence](../../../experiments/expressions/plan/Fence.lean)
starts from the execution proof, recovered and installed laws, plan,
chosen tree, root link and run definition. It follows types, bodies and
mutual groups through definitions and theorems of six modules.
Other modules and other declaration kinds, including type formers, stop
the scan. The traversal records their names. A dependency behind a stop
can change without detection.

[Associate](../../../experiments/expressions/plan/Associate.lean)
runs after importing the client proof. It checks the selected rows and
character quotation against the input, retains the ordinary depth and
use diagnostics, checks the expected applications, then compares the
quoted records to fresh lookups there. [Inspect](../../../experiments/expressions/plan/Inspect.lean)
also checks the approved closure and ordered stop list. The comparison
of record quotations includes the raw types and proof terms, including
information ignored by the ordinary source correspondence test.

This step relies on the host for obtaining the intended approvals and
bytes, importing compatible modules, enumerating dependencies, quoting
faithfully and actually running the comparisons. Refreshing approval
from a changed build loses protection against that change. Identical
records do not identify an import event. An old compiled proof module
loaded against an incompatible dependency is outside this experiment.
The replacement trials rebuild all dependent client proofs they use.
The [compiler override trials](runtime/README.md) give separate reasons
to inspect executable dependencies. This experiment covers the named
reader. The [ordered consumer](ordered/README.md) additionally needs
its wrapper keys and selected proof applications.

## Replay

From the project shell run `bash experiments/expressions/named/replay.sh`.
Use the directory printed on its first line as `named` and run
`bash experiments/expressions/plan/replay.sh "$named"`. Append one
or more of `trial0`, `trial8`, `trial64`, `chain124` and `chain125` to
select projects. Use fresh directories. Only use trusted local projects.

The named suite checks the wrong scope, reporting the right child of
`user_reuse` at depth two. In the [replacement controls](../../../experiments/expressions/plan/controls.sh)
for `trial0`, every version builds the ordinary execution and shared row
proofs and still reports 84.

| Change | First distinguishing check |
|---|---|
| Replace the second selected child with an alias | Existing path check reports the right child of row zero |
| Keep the child and change just its inferred index | Complete application of row zero |
| Wrap the supplied law proof in identity | Stored proof of the authored law |
| Wrap the input handler result in identity | A generated proof under the input helper |
| Change the twin's definition from a reference to an alias of it | Stored body of the twin under the unchanged root |
| Add an unrelated definition | All checks still pass |

## What gets retained

These are single private runs using Lean 4.35 with one worker per
invocation and the profiler enabled. Other jobs were active. Use them
to compare orders of magnitude, especially where a larger case was
faster. The chain cases replace the argument in the eight-doubling file.
The unused rows remain in the authored file and are still captured. The
old recursive expansion crosses its depth limit between 124 and 125.
Both shared derivations succeed.
The measurements predate reducing the import of `Spelling` from
`Realization` to `UseTable`. This lets a generator reconstruct indices
before the installed client exists.

| Input | Associated records | Closure | Discovery ms | Quotation ms | Rescan ms | Closure comparison ms |
|---|---:|---:|---:|---:|---:|---:|
| 0 doublings | 149 | 119 | 14 | 158 | 17 | 27 |
| 8 | 165 | 135 | 13 | 131 | 15 | 25 |
| 64 | 277 | 247 | 20 | 131 | 25 | 30 |
| 124 aliases | 403 | 363 | 25 | 129 | 31 | 31 |
| 125 | 405 | 365 | 24 | 120 | 33 | 32 |

The first count combines source and immediate application requests.
The approved closure overlaps those records and additionally keeps
146 stop names in each run. Discovery starts after the reference import.
Quotation includes installation of the record data. Rescan uses the
client environment. The last column checks the approved records and
both name lists. The separate association of immediate and source
records took about 13–19 ms. The application check took under 1 ms.
These intervals exclude reading, selection and the existing verifier.

| Input | Imports s | Type checking s | Generated proof file B | Derived object B | Eight objects B |
|---|---:|---:|---:|---:|---:|
| 0 doublings | 12.7 | 16.4 | 2885 | 94192 | 1931536 |
| 8 | 7.3 | 33.1 | 5869 | 163184 | 2051176 |
| 64 | 7.4 | 45.4 | 27304 | 646632 | 2894232 |
| 124 aliases | 7.6 | 151.0 | 37068 | 955592 | 3450240 |
| 125 | 7.8 | 112.5 | 37355 | 962640 | 3462720 |

Sum the profiler's import and type checking entries for Base, Live,
Approved, Derived, Bindings, Checked, Client and Associate. These are
stage totals, excluding reusable support modules, earlier project builds,
the generator invocation and controls. The printed wall times include
other costs. Do not add the finer measurements above to these numbers.
The sizes count the generated Lean file containing the row list and
proofs, its compiled module and the sum of the eight compiled module
files. These include declaration and import metadata. They measure
neither proof terms alone nor the memory needed to load the environment.

The producer still scans pending references during selection. The proof
uses list lookup per row and declaration lookup in a combined list.
Sharing avoids expanding the program, but repeated scans can have
quadratic cost. At 64 doublings the selected proof file is still only
27,304 bytes. The cost of kernel replay warrants trying a separate
indexed table with checked local equations before requiring this evidence
on ordinary builds.
