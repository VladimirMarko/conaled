# Offline audit of the default library

A fresh build from the archived compiler and sources reached the
same per-module audit counts as the pinned managed build. The
dependency closure required 9,031 package jobs and 6,118 project
jobs. An independent traversal found exactly the same 288,800
logical roots as the ordinary audit on the recovered environment.

The strongest control was a failure of coverage. Leaving all the
compiled files in place while moving one source made the ordinary
standalone audit pass with 55 fewer declarations. The independent
check below caught that loss. After restoration every module
count matched again and the root sets agreed.

Archive the expected paths and identities separately from the
build. Recover by checking inputs first, rebuilding in isolation
and requiring an independent coverage check alongside the axiom
verdict. Keep the managed workflow for acceptance.

## Independent inputs

Use the [accepted project revision](https://github.com/VladimirMarko/conaled/tree/229077eac4ca8434ecefc91adb861a3118e2da5f)
as a recovery point. Trust this identity through a separate channel.
Preserve its original archive, trusted inventory and digest list
separately from the working restore. The x86-64 Linux host, installed
Lean 4.35.0 including the kernel and standard library, Python 3.13.15,
loader and nine package archives use the [controller drill](offline-recovery.md)
trust boundary. Replace only source.tar. Verification checked the old
digest list and all twelve old archives, then the new project tar
(436,152,320 bytes) and inventory. Use these SHA-256 identities.

```text
4d379a2741b0ee7d8e560c606ffcd7345375c05125436d0269079c3e4c158736  project.tar
14da467e54ce9dac575d70a2653e7db72231c595f3fdc02bf9c668937bf78085  inventory
2bec8bc40938cdc46f1bc7775a0454319127550cf752bf9651283c4e9093ea00  authenticated
```

Generate the inventory from the pinned Git tree in Git order, one
line per Lean path at the root or within Applications, Examples or
SquareKit. Append scripts/project_sources.py, lake-manifest.json,
lakefile.toml and lean-toolchain in that order to get the paths for
the authenticated list. For each of these 6,122 paths the extracted
bytes matched the Git blob. The list has lowercase SHA-256, two
spaces, the path and LF for each. An attacker who can replace the
expected identity can defeat this check. A fresh archive may differ
due to metadata.

## Dependency closure

The Git inventory agrees with expansion of the SquareApplications
library globs and with recursive Lean source dependencies starting at
ProofAudit. The production source list agrees after reserving
ProofAudit itself. This is the default library and audit, excluding the
extract-searchtree executable, separate experiments and generated
documentation. The scanner uses `lean --src-deps`, with project first
and then the reversed package manifest in LEAN_SRC_PATH. Resolve every
reported path, visit sources once and stop at the retained toolchain.
Reject a cycle, package imports of the project and unexpected roots.
At this revision ProofAudit has a single direct project dependency,
SquareApplications. That file is part of the authenticated input.
The scanner found 1,670 distinct direct source dependencies there,
including implicit imports. No import file had to be generated.
Every dependency outside the retained toolchain resolved before
compilation began. Generated declarations inside those modules
are a separate matter for the root check below.

| Source | Jobs |
|---|---:|
| Project including ProofAudit | 6,118 |
| Mathlib | 8,625 |
| Batteries | 195 |
| Aesop | 132 |
| ImportGraph | 35 |
| Qq | 14 |
| ProofWidgets | 13 |
| Plausible | 13 |
| LeanSearchClient | 4 |
| Cli | 0 |

There are 15,149 jobs and 63,573 dependency edges including references
to 242 distinct retained tool sources. The longest path in the job
graph has 260 vertices. The scanner spent 261 seconds on discovery
before compilation. A clean check and unpack took 18 seconds.

Imports alone are insufficient. The reachable package sources contain
literal includes of six Penrose inputs and nine JavaScript files.
Mathlib reads commutative.dsl, commutative.sty,
triangle.sub, square.sub, monoidal.dsl and monoidal.sty from
widget/src/penrose. ProofWidgets reads interactiveExpr, filterDetails,
htmlDisplay, htmlDisplayPanel, makeEditLink, ofRpcMethod,
penroseDisplay, RefreshComponent and exprPresentation from widget/js
with the .js extension. All fifteen files were in the archives. The proof audit
runs the Python project inventory. This inspection of literal paths
cannot rule out computed file names or arbitrary elaboration effects.
The isolated run tests the sufficiency of the extracted inputs on
this platform.

Lake's Mathlib update hook can try to download a cache. ProofWidgets'
widgetJsAll target can install npm dependencies and regenerate assets.
The drill invokes neither hook. It trusts the archived JavaScript
bytes, with no claim about rebuilding them from TypeScript. It uses
the three Mathlib options pp.unicode.fun=true, autoImplicit=false and
maxSynthPendingDepth=3. Lake-specific lint settings, including
Batteries' missing documentation warning, are outside this comparison.

## Schedule

Use up to two Lean processes with one worker each. Topologically release a job
only when each internal import has succeeded, and take the last
available job first. Put each package's outputs under its own
.lake/build/lib/lean in the restored tree. Use LEAN_PATH in the same
order as the source search. Run from the corresponding package root
with a relative Lean source path and `-j1 -EhasSorry -o` followed by
the output path and source. Require success and an emitted file before
recording completion. A separate check of the ordered completion log
tests that each job appears once and every predecessor has already
completed. A failed job stops the schedule. Discard unverified outputs
and repeat from verified inputs to recover.

## The omitted module

At this revision the ordinary audit on the fresh outputs and the
[managed run](https://github.com/VladimirMarko/conaled/commit/229077eac4ca8434ecefc91adb861a3118e2da5f)
agreed on all 6,117 triples by module. The audit excludes itself.
Both counted 288,800 logical declarations including 168,849 theorem
declarations and zero excluded runtime declarations. Across these
roots the transitive axiom union was propext, Classical.choice
and Quot.sound.

I removed the source for Examples.StyleHints in two separate tests.

* Before compilation, repository inventory alone returned a list
  without the file. Comparing that list to the trusted paths caught
  the omission. Restoring the file restored exact agreement.
* After compilation, I retained every compiled file and again moved
  that source out of the tree. Running the standalone production
  audit on this reduced filesystem **passed**, reporting 6,116
  modules, 288,745 logical declarations and 168,841 theorem
  declarations. The difference is exactly the 55 roots and eight
  theorems of Examples.StyleHints. The axiom union did not change.

An independent enumeration on the same incomplete inputs failed
with a missing root. The first reported name on this run was
`StyleRepair.TextEdit.Names.Relative.Hints.examine._proof_1`.
The implementation of the affected module and its generated proofs
were still in the imported environment. Losing the source changed
which owners the production audit considered. It was unnecessary
to edit a proof or introduce a forbidden axiom to expose the gap.

This experiment ran the audit directly. It bypassed candidate
identification, repository integrity checks, missing-source checks
and recompilation in the managed pipeline. It does not show that
pipeline accepting an incomplete tree. It shows why the identity
and coverage evidence must accompany the audit.

## Cost and interruption

The twelve necessary archives together occupy 3,970,007,040 bytes,
before the inventories and recovery procedure. The compiler produced
45,155 package files totaling 6,137,248,096 bytes and 6,158 project
files totaling 3,075,782,728 bytes, including ProofAudit. These are
sums of file lengths within the previously absent .lake directories.
Reserve additional space for unpacked inputs, logs, temporary files,
filesystem overhead and any retained checkpoints. The 15,149 jobs
are successful jobs. Neither these counts nor the two worker limit
give a bound on peak memory.

The host hibernated during this experiment. Later the build process
ended on a termination signal with 6,919 successes in the journal.
No Lean error explained the termination. There is no uninterrupted
end-to-end time measurement. The following recovery depended on
continued trust in this particular disposable tree.

1. Confirm that no old worker can publish further outputs. Freeze
   the completion log and dependency graph. Check uniqueness and
   predecessor order for every completion.
2. Compare the set of emitted .olean paths with exactly those jobs.
   Check that every file is nonempty and every auxiliary output has
   an owner in that set. All 21,283 files passed. No partially
   written outputs for other jobs remained.
3. Recreate the isolated environment with the same inputs. Remove
   completed jobs and their incoming references from the schedule.
   Build the remaining 8,230 jobs, appending completions. Check
   the combined log again against the original graph.

A digest taken after interruption pins the observed log. It cannot
establish the integrity of an earlier write. A truncated but nonempty
file, stale side output or wrong result at the right path could
pass the path checks. If continuity of trust is in doubt, discard
the disposable tree and start with a new verified extraction.
The branch taken here permitted an interrupted cold build to finish
without importing any preexisting package or project outputs.
It does not license this shortcut in production.

## Reproduce the comparison

Use the [archive and launcher instructions](offline-recovery.md#repeating-the-drill)
with a fresh private extraction for the above revision. Retain the
package, host and tool archives unchanged. Extract the verified
project.tar instead of source.tar, and place the independent
inventory in /work/inventory. Create the source list with
`git ls-tree -r --name-only 229077eac4ca8434ecefc91adb861a3118e2da5f`
and filter it as described above. Use the same namespace invocation
for each stage with the appropriate replacement for test-offline.py.
The following procedure specifies the drill independently of the
private logs. Keep the trusted inputs outside the disposable tree.

1. Compare each extracted input with the authenticated list. In
   /project run the archived Python on scripts/project_sources.py
   with no arguments. Convert each JSON module name to a path
   by replacing dots with slashes and appending .lean. Compare
   with the trusted inventory minus ProofAudit.lean. Expand the
   single lean_lib entry in lakefile.toml independently. A glob
   ending in .+ includes every Lean file below the corresponding
   directory, and a plain module contributes its own path. For the
   first omission control move Examples/StyleHints.lean outside
   /project and rerun the filesystem comparison. Require that
   exact missing path, restore it and require equality again.
   Refuse preexisting .lake directories in the project or packages.
2. Use the dependency walk and schedule above. For exact comparison
   store a Python dictionary keyed by absolute source path string,
   with one sorted list of distinct absolute dependencies per job,
   including the tool paths. The SHA-256 of Python's
   `json.dumps(graph, sort_keys=True).encode()` with each list
   sorted as strings is
   `56e5affe4cda11c5ea9417bf86eb30676ad827b49bf6d5b7527a3aa32df2f390`.
   The only roots are /tool, /project and /packages as above.
   For example, in the isolated Python process, the following
   builds the path set for a source file given by absolute path
   `p`. Here `roots` lists /project and the package directories
   in the search order described above.

```python
from pathlib import Path
from subprocess import check_output
import os

def dependencies(p, roots):
    env = {"LEAN_SRC_PATH": os.pathsep.join(map(str, roots))}
    lines = check_output(["/tool/bin/lean", "--src-deps", p], env=env, text=True)
    return sorted({str(Path(s).resolve(strict=True)) for s in lines.splitlines()})
```

3. In /work/names store the independent list of project modules
   excluding ProofAudit, one dotted name per line. In a copy of
   ProofAudit.lean insert the following check inside auditProject
   immediately before binding `enumerated`. This follows the
   [reference traversal](../../experiments/bootstrap/Reference.lean)
   over environment constants. It matches the production safety
   filter and compares sets before axiom collection.

```lean
  let trusted := NameSet.ofArray ((← IO.FS.lines "/work/names").map String.toName)
  let actual := NameSet.ofArray (owned.map (·.1))
  let mut total := 0
  for (name, info) in env.constants do
    let some index := env.getModuleIdxFor? name | continue
    if trusted.contains env.header.moduleNames[index.toNat]! && !info.isUnsafe then
      unless actual.contains name do
        throwError "Reference root missing from production: {name}"
      total := total + 1
  unless total == owned.size do
    throwError "Reference count {total} differs from production {owned.size}"
  logInfo m!"Exhaustive map reference agrees on {total} distinct roots."
```

4. In the disposable tree alone, move Examples/StyleHints.lean
   outside /project, leaving its outputs in place. Run both
   the original and the instrumented sources through
   `/tool/bin/lean -j1 -EhasSorry --stdin` from /project with
   the same LEAN_PATH. Restore the source even on failure.
   Repeat the instrumented check with the full source inventory.
5. Compare the per-module triples of safe declarations, theorem
   declarations and unsafe runtime declarations in the full
   runs with the corresponding managed output from the pinned
   revision. Require the complete independent module set, one
   triple per module and no mismatches. Compare the axiom union
   and final verdict separately. To use the managed comparison
   without the original log, sort the 6,117 rows by dotted module
   name in Unicode code point order. Write each name followed by
   its three decimal counts in the order above with single spaces
   and a final LF on each row. The UTF-8 SHA-256 of that table is
   `c4fd5c5c1f959cba998566c17f6e371263609908b048d89bc3ed09160fbcc478`.

## Which checks transfer?

For [#43](https://github.com/VladimirMarko/conaled/issues/43)
the trial distinguishes two obligations. A scheduler can process
all of its input graph in the correct order and still miss a
source. An optimized enumeration can match an exhaustive scan
relative to the supplied owners and still start from an incomplete
set of owners. Check inventory equality separately from both.
The comparison here uses the same Lean environment, module ownership
metadata and safety test in both enumerations. Agreement on counts
between builds does not establish cross-build equality of names
or proof terms. The traversal checks the choice of roots.
It relies on the ordinary axiom collector and its imported
dependency summaries for the verdict.

For [#222](https://github.com/VladimirMarko/conaled/issues/222)
recovery requires evidence linking outputs to inputs, including
assets read during elaboration. The interrupted run retained a
trusted working directory. Its completion checks alone cannot
justify reuse across unrelated builds or after possible tampering.

For [#591](https://github.com/VladimirMarko/conaled/issues/591)
this is a recovery experiment with an existing compiler. It
rebuilds package and project Lean artifacts from the archived
inputs. It trusts the toolchain, runtime, imported standard library
and kernel. It does not bootstrap the compiler, reproduce native
binaries, independently check the kernel or replace the production
controller. The isolation tests offline sufficiency for this run.
Treat the archived code as trusted executable input.
