# Checking named programs before expansion

Two author definitions refer to exactly the same input. Changing which
one a caller uses leaves the program equal in Lean. Editing the definition
later can give a different result. In the small trial the outputs start
at length 84. After the same edit one length becomes 148 and the other
stays at 84.

Keep the resolved program references until the consumer tells us what
it needs. For checks about the chosen source, keep both occurrences even
when their targets are identical. For the value of a closed expression,
share the result for fixed inputs and action. For an expression with
local variables, share a function of its environment. Keep the ordinary
[tree reader](../family.md) available for consumers that want the tree.

## Design decision

The [brief](brief.md) asked whether this required changing the core
language. Three independent assessments informed the experiment.

* [Semantics](semantics.md) asked for separate source and handoff checks,
  and pointed out two invocations of the same open expression that must
  return different values. Exact natural lengths work even at depth 64.
* [Alternatives](alternatives.md) suggested interpreting rows as functions
  on local slots while keeping the existing tree for the installation
  theorem. We also cache a value for each closed row so that repeated
  function calls cannot unfold the doubling chain.
* [Costs](costs.md) located the first expansion before the ordinary tree
  printer, predicted the reader depth limit and suggested building small
  proofs using earlier results. The trial retains the two author names
  for the current slots. This adds two rows and two uses compared with
  writing both slots inline.

The result needs ordinary author definitions, a separate reader and a
Lean library. No new primitive is needed for this case. The library
proves one interpretation correct. A compiler for arbitrary shared
programs still needs a way to express the requested reuse in its target.

## What is checked

The [source generator](../../../../experiments/expressions/named/make.py)
keeps the handler from the [law trial](../law/README.md). Both `alias`
and `twin` name `xref`. The first row concatenates them. Each subsequent
row concatenates its predecessor with itself. The last row supplies
the seed of a local computation with another local inside. The outer
alias is also used underneath a weakening in `inner`. Its second use is
at depth zero after stepping out of the binder. The inner computation
appears both at depth one and under a weakening from depth two.

1. [Pick](../../../../experiments/expressions/named/Pick.lean) reads
   bytes, compares all declarations against the imported environments
   and requests the resolved definitions. Both readers use the same
   [interface check](../../../../experiments/expressions/family/ReadPlan.lean)
   including the exact action invocation and the explicit law requirement.
2. [Selection](../../../../experiments/expressions/named/UseTable.lean)
   processes the declarations in reverse order. Each needed row has a
   list of incoming uses. Check the requested context against its type
   at every use, read the body once and request its immediate dependencies.
   Earlier global resolution rules out forward uses. A remaining request
   fails. Paths are relative to a definition. They distinguish left and
   right even when both refer to the same name. They do not enumerate
   every path from the root. Name resolution and partitioning pending
   requests can still take quadratic work.
3. Each [link](../../../../experiments/expressions/named/Link.lean)
   carries the tree, its equation with the author definition and a
   result with a proof. The generated file applies ordinary constructors
   to earlier links. The checker imports it and examines the selected
   definitions' types, heads, depths, immediate use names in order and
   the final projection. Changing `row0/right` from `twin` to `alias`
   passes the Lean proof and the length check yet fails this comparison.
   The law client separately inspects the actual application of the
   selected proof. Giving the proof from which that law was built also
   fails its check.

The comparison ignores inferred expression indices inside a constructor
application. Lean checks those by conversion. It also permits additional
declarations and trusts the imported libraries. The generator, environment
capture and identity of loaded artifacts remain host responsibilities.
As in the [dependency study](../frontier/README.md), knowing the selected names
alone does not establish that their dependencies are unchanged.

[`admitted`](../../../../experiments/expressions/named/Observe.lean)
combines a successful source check and an imported row check with the
installed proof. These are hypotheses. The CLI splits the source check
into the same stages for timing. There is no kernel proof that the CLI
ran them or that the environment supplied to this conditional theorem
is the one used to build the installation. The program equation, lowering
and execution of the installed definitions hold independently. In
particular `observed` proves the exact length and unchanged saved stack
for arbitrary words of lengths one and three.

## What is shared

In this length interpretation, the two parameters have lengths one
and three. Each closed row stores a number. Each open row stores a
function, proved correct on all assignments whose outermost inputs
have those lengths. Only the current invocation's argument is added at
a binder. Its body can call the function again on a different argument.
`changed_slot` checks that `inner` returns 5 on 4 and 21 on 20. Caching
by name and scope depth would give the wrong second result.

For n doublings the seed length is 2^(n+1). The handler doubles the
seed and applies its body twice. At outer slot v, the inner seed is
v + 1 and the inner handler returns 4(v + 1). Applying that update
twice produces 2^(n+6) + 20. The result at n = 64 is
1,180,591,620,717,411,303,444. The replay checks this independently
calculated number against the executed length observation. The theorem
relates the stored result to the author program. It does not prove this
closed formula for a family of generated files.

The trial assumes fixed input lengths, the specified two iterations
and addition. It never evaluates an arbitrary open row just once and
assumes that value applies everywhere. It also does not bound the
number of invocations in a general program. A chain of open rows calling
their predecessor twice could still expand. The saved names are local
to a snapshot. Across edits one needs occurrence tracking and a check
of the relevant dependencies and inputs, as in the
[linked repair experiment](../../linked-repair.md).

## Measurements

The ordinary emitter prints author references. The first doubling
during independent selection is in `program` in the family reader.
Reading a reference visits its definition and a concatenation visits
both children. Reaching the leftmost input below n rows of doubling
requires 2n + 7 reader steps, starting with the example reference.
The ordinary budget of 128 therefore rules out n = 61 even before
considering the other branches. A single chain ending at `xref`
exercises the boundary cheaply. The ordinary route accepts 124 aliases
and rejects 125. The named reader accepts both, with a separate local
budget of 128 for each body. The source parser has its own depth check.

| Doublings | Source bytes | Project bytes | Ordinary selection bytes | Named selection bytes | Rows | Uses |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 9292 | 50863 | 201 | 1224 | 9 | 11 |
| 8 | 9628 | 52797 | 11421 | 2352 | 17 | 27 |
| 64 | 12144 | 66950 | skipped | 10467 | 73 | 139 |

The rows have bounded body sizes in this family except for growing
identifiers. Counting bytes must include those names. The ordinary
selection prints all 2^(n+2) − 1 tree constructors of the seed before
the rest of the expression. The table counts source bytes of the
selected Lean file, excluding its library. A tiny tree can be cheaper.

In one local run at 64 the Python emitter took about 26 ms. The Lean
process building the author project took 1.65 s. In the selection
process importing environments cost 5.49 s, parsing 8 ms, comparing
the source to the capture 123 ms, selecting 4 ms and writing 119 ms.
Building the generated selection took 1.32 s. A separate process
repeated the comparison and spent 102 ms checking the imported links
after selection. The observation module including its proofs and printed
result took 1.19 s. Process times include startup, elaboration and
kernel checking together. No timing isolates kernel time. The large
result needs 71 bits and each doubling adds a bit. Storing every
length takes quadratic total bits for this family.

A second pass uses Lean's cumulative profiler on the same files.
These are milliseconds from one run. The named selections import the
author project through the installation. At eight doublings the
ordinary selection is the expanded tree and the named one also
constructs the length evidence.

| Doublings | Module | Import | Elaboration | Type checking | IR compilation |
|---:|---|---:|---:|---:|---:|
| 0 | Project | 936 | 90.4 | 8.25 | 0.632 |
| 0 | Selected | 958 | 6.25 | 0.972 | 0.0952 |
| 8 | Project | 958 | 89.8 | 7.71 | 0.696 |
| 8 | Ordinary | 978 | 26 | 0.104 | 0.0394 |
| 8 | Selected | 917 | 11.1 | 1.54 | 0.174 |
| 64 | Project | 945 | 112 | 8.57 | 1.21 |
| 64 | Selected | 920 | 44.4 | 5.69 | 0.749 |

Import dominates this sample. The named selection at eight reduced
elaboration time while increasing the type checking counter. These
are Lean's own categories and may overlap. IR compilation covers
just one compiler stage. Profiling adds overhead. Do not add the
columns together or subtract them from the unprofiled process times.

At eight doublings one dynamic probe took 0.35 ms for lowering, 27.8 ms
for [stack assembly](../assembly.md) and 33.3 ms for execution. Passing
the plan as a parameter matters. A probe on a closed constant reported
under a microsecond each for lowering and assembly because the compiled
probe could move work outside the interval. These are interpreted
samples with a warm build. They give no general time or heap bound.

## Replay

Run `bash experiments/expressions/named/replay.sh` in the project
shell. Keep the printed directory for the files and logs. Internal
timings are nanoseconds. `write` and `check` contain the occurrence
lists and stage times. `Boundary` compares both selectors on a common
parsed input with different reachable seeds and checks a wrong-scope
edit before relying on Lean's type checker.

For small cases [Small](../../../../experiments/expressions/named/Small.lean)
proves the two choices equal and checks the actual word, length and
saved slot. At 64 the script skips the tree baseline, ordinary lowering,
instruction generation and word materialization. The stored length says
nothing about letter order. A next experiment should reuse closed
rows in the [network interpretation](../compressed/README.md) and test
positions that distinguish a swap of equal-length payloads.
