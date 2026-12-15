# When can a compiled caller be reused?

Even a fresh call with an elementary proof by reflexivity can execute
an old specialization. In these trials we deliberately mix generations
of independently compiled Lean files in disposable directories. Ordinary
project builds and their caches stay separate. Nothing here indicates
a failure of the repository's integrity guard.

Run from the repository root in the Linux project shell with the
pinned toolchain and its C compiler.

```sh
bash experiments/expressions/closure/replay.sh
```

The first evidence directory contains the two proof modules. The second
contains the compiler traces, sources for each observation and results.
The session trial removes its temporary installation on exit.

## Which calls change?

[The matrix](../../../../experiments/expressions/closure/matrix.sh)
builds Earlier with the original provider. It changes five occurrences
of the string old to new, recompiles the provider, and builds Later.
The two callers use the same five actions. A fresh module imports
one or both callers and also calls the actions directly. For each
row it proves by reflexivity that the logical result is five new
strings. The table marks an old string with **o** and a new one with
**n**. It records the observed results of `#eval`, `lean --run` and
a separately linked executable. All three agree in each cell.

| Imports in order | Fresh direct call | Earlier | Later |
| --- | --- | --- | --- |
| Provider alone | nnnnn | | |
| Earlier | onnon | onnoo | |
| Later | nnnnn | | nnnnn |
| Earlier, Later | nnnnn | onnoo | nnnnn |
| Later, Earlier | onnon | onnoo | nnnnn |
| Earlier after rebuilding | nnnnn | nnnnn | |

1. The class argument triggers specialization despite `noinline`.
2. Disabling specialization throughout leaves the class call current.
3. The ordinary function argument passes through here.
4. Requesting specialization for the same function argument brings
   back the order dependence without a class.
5. Inlining embeds the old literal in Earlier. Direct calls still
   get the new one.

[The source trace](mechanism.md) explains why specialization and
inlining have different effects. The replay checks for cache hits
naming recent in the forward order and prior in reverse. Each trial
starts separate processes. A process restart, the same unordered
set of imported modules, and the names of the declarations called
by the new source all fail to distinguish the two direct results.
For these orders the identity of the winning specialization suffices
given its generation. The same name can denote different code after
rebuilding. Disabling one optimization gives no general guarantee.

## What a smaller record needs

[Capture](../../../../experiments/expressions/closure/Capture.lean)
models a fixed table of tasks. A task reads a key from the outside
world or runs a deterministic protocol that can ask for other tasks'
outputs. Its next choice can depend on the entire query history. The
returned value can include the full compiled artifact and imported
compiler state. `Built` requires a finite derivation for every actual
query. It imposes no termination condition on the unused branches.

The [coordinate query library](../../../../Applications/Selection/CoordinateQueries.lean)
already proves replay and determinism. `common` combines two sets of
answers into one when they agree on the intersection of the two
executions' reads. Both traces replay against that one set. Hence
even when discovery is adaptive, agreement on the shared reads
forces the same trace. This step lets `Built.unique` compare two
trees of subbuilds without needing evidence for unused tasks.

`Built.replay` transports an old derivation to any environment matching
its external reads. `Built.reuse` therefore gives equality with any
fresh build under that condition, even if the new record includes other
keys. A version comparison must imply equality of the values the
protocol reads. A captured name or a theorem about a source expression
alone cannot justify the premise. The rule table must also stay fixed.
Represent changes of compiler, flags or lookup policy as inputs or
invalidate the table.

[Lookup](../../../../experiments/expressions/closure/Resolve.lean)
proves a lower bound. A successful first lookup can skip the second
location. A fallback always needs the earlier absence in its record.
Otherwise we could add a different earlier value and replay both
answers, violating uniqueness. This model concerns two locations
with optional strings. It does not formalize the Lean module loader.

## Applying the criterion

[The installation trial](../../../../experiments/expressions/closure/owner.py)
starts with a clean build. It uses the [session command](session.md)
with two checked entries at each step. Each fresh session receives
four requests, alternating `echo` and `plain` on x, then on y.
The entries have separate functions, predicates and proofs. Both
share the parser and printer. The first entry uses
`act` through Facade. That import brings in Client, whose definition
`unused` is absent from the source expression for the selected call.
Its specialization still supplies executable code. The second entry
uses `current`, an ordinary function in Tone that performs the same
task for this instance without the class argument. Starting even a
new session with newly built author modules does not fix stale
libraries beneath those modules.

| Change | Provider alone on x | echo on x | plain on x | Both on y |
| --- | --- | --- | --- | --- |
| Clean installation | | first | first | soft |
| Recompile unrelated Other | first | first | first | soft |
| Earlier Tone shadows the old one | hidden | first | hidden | soft |
| Replace Tone in place | second | first | second | soft |
| Rebuild callers too | | second | second | soft |

Blank cells indicate that the separate provider probe was omitted.
In both mixed runs the same process returns answers from different
generations even though both entry selections check.

The last three session runs deliberately bypass a rejected reuse
decision for observation. The old record correctly fails even after
the rebuild. A new trusted build can issue a new record. Merely
discovering a directory of artifacts gives an unknown result.

The owner compares three policies against the same fixed workload.
All include exact file contents and paths. Each stores the initial
record and reads the current one again on each check. The numbers
below give retained payload and the same read cost again on a hit.
They exclude path strings, metadata and interpreter overhead.

| Policy | Records | Payload bytes |
| --- | ---: | ---: |
| Freeze both complete directories | 8 | 49,519 |
| Check each producer's inputs and output separately | 15 | 121,751 |
| Compare each consulted path once | 9 | 45,407 |

The full snapshot rejects changing Other. The other two accept that
change and reject both provider changes. Their fixed import table
covers Tone, Client and Facade. The separate checks duplicate Tone
and Client reads. The smaller record removes duplicates and the
unrelated library while retaining three negative probes. The pilot
numbers can vary by build. The deduplicated check still performs
lookup during discovery for each use. It saves payload reads.
Checking whole byte strings can inspect the entire payload. No
comparison compiles anything. Building from scratch invokes Lean
four times including Other. After replacing Tone the trial runs
three further compilations to restore the whole directory, two
for the actual callers. All observations pay separately for the
session setup and execution described in the session guide. Each
session invokes Lean for three providers, the disjointness check,
two generated modules, the session module and one runner. The
five sessions therefore take 40 invocations plus three separate
direct probes. These are separate from the library rebuilds.

This is a closed experiment. The known templates and clean build
supply the import lists and provenance. Only these simple module
names in two directories can change. Both directories contain
ordinary files and remain stable during a check and its use. The
toolchain, other search locations, generated sources, project
libraries, runtime and commands are fixed. External effects and
other dynamic reads fall outside this model. For arbitrary projects,
return unknown without trustworthy coverage of those inputs,
the actual resolution order and all consumed objects. The Lean
theorem proves a conditional statement about the protocol. The
experiment gives evidence about these fixtures. Neither certifies
Lean code generation, maps every compiler read to a key, or proves
an executable equivalent to its logical meaning.
