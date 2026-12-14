# Choose the input proof for a replay

**Start with `inline` for a fresh batch.** In this trial it was faster
to check the complete batch in one Lean process after
generation than to prepare a new module for every file. If the checked
modules are already available, `reuse` was cheaper. For a library of
independent consumers it also keeps the consumer objects small.

The [script](proof-scripts.md#replay), [shared path](shared.md#replay),
[three assignments](assignments.md#replay) and [repair](repair.md#replay)
examples now use inline evidence. The earlier line modes `emit`,
`counter` and `prepare` still work on their original examples.
Line evidence used fewer stored bytes than inline evidence on the
small examples. It was much slower to check and ran into a kernel
depth limit on the long repair.

## Commands

Build the imports in the project shell. Keep generated files in a
fresh directory for each run.

```bash
lake build Examples.ReplayText Examples.CharacterSource Examples.SharedReplay
python3 scripts/test-prepared.py
python3 scripts/test-shared.py
lake env python3 scripts/benchmark-text.py
```

The [benchmark](../../../scripts/benchmark-text.py) runs on Linux.
Pass `--case edit` to select just the edited proof. For
[Derive](../../../scripts/Derive.lean), use `inline` in place of `emit`
or `inline-counter` in place of `counter`. For reuse, generate
[prepared character modules](characters.md#replay) for both files,
then use `reuse` or `reuse-counter`.

For [Shared](../../../scripts/Shared.lean), put the mode after
`--`. One invocation can check many claims. To share inputs between
separate invocations, prepare each file at its zero-based position.
The following script includes an independent check of the result.

```bash
set -eu
out=$(mktemp -d)
files=(experiments/interpretations/sharing/{source,routes,target,models}.rows)
shared_request() { lake env lean --run scripts/Shared.lean "$@"; }
check_request() {
  lake env bash -eu -c '
    export LEAN_PATH="$1:$LEAN_PATH"
    cd "$1"
    lean -EhasSorry -j1 -o "$2.olean" "./$2.lean"
  ' _ "$out" "$1"
}
for i in "${!files[@]}"; do
  shared_request "${files[i]}" -- prepare "$i" >"$out/PreparedInput$i.lean"
  check_request "PreparedInput$i"
done
shared_request "${files[@]}" -- reuse \
  forward move goal test flipBack:stopped 0:0:0:2:2:2:1:1:1 \
  reverse move goal test fixedBack:stopped 0:0:0:1:1:1:2:2:2 >"$out/Rows.lean"
check_request Rows
```

## What must still be proved

The [generator](../../../Examples/ReplayText.lean) is untrusted.
In inline mode the reference text is a string literal. In prepared
mode it is the text embedded at preparation. The consumer separately
uses `include_str` at every resolved path. Its agreement proof checks
string equality before using the proposed token rows. A list of
characters supplies the [tokenization proof](characters.md). A change
as small as one final newline therefore invalidates the saved proof
even if every row is unchanged. This concerns the exact strings read by
Lean, including their UTF-8 contents. It says nothing about files after
checking or a symlink retargeted after path resolution.

The shared consumer concatenates the checked rows in input order and
supplies that exact list explicitly to `Shared.verify`. The same
`Shared.Evidence` and `Script.Verified` conclusions are required in
all modes. The [three clients](../../../experiments/interpretations/sharing/Clients.lean)
still recover both assignments, the selected citations, target leaves
and result tables. In particular the first and third clients have
identical outputs. Changing the third citation to the first fails
replay. Other controls change an unused model, an early binding, the
selected proof, whitespace and the input to a refutation.

## Measurements

One local run used fresh generator and checker processes, prebuilt
imports and one Lean checking worker. Generation includes reading
inputs, resolving the requests and rendering the module. Checking
includes process startup, imports, elaboration and object writing.
The profiler's kernel column sums the reported type-checking times
within that check. RSS is the largest individual process peak.
Prepared totals include all preparations and the consumer. The last
column counts generation and checking of that same consumer alone.
These are individual observations. Resolve close calls by measuring
your workload.

| Case | Mode | Generate s | Check s | Total s | Kernel ms | Peak MiB | Object bytes | Consumer s |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| short | emit | 1.22 | 9.47 | 10.69 | 8252 | 5252 | 408192 | 10.69 |
| short | inline | 1.26 | 1.88 | 3.14 | 538 | 3956 | 452824 | 3.14 |
| short | reuse | 3.75 | 4.17 | 7.92 | 540 | 3929 | 526696 | 2.79 |
| edit | emit | 1.25 | 12.67 | 13.92 | 11410 | 6365 | 456840 | 13.92 |
| edit | inline | 1.28 | 2.08 | 3.36 | 670 | 3983 | 504808 | 3.36 |
| edit | reuse | 3.88 | 4.37 | 8.25 | 668 | 3953 | 581256 | 2.89 |
| parts | emit | 1.27 | 11.13 | 12.40 | 9822 | 5080 | 617288 | 12.40 |
| parts | inline | 1.26 | 2.83 | 4.09 | 1335 | 4040 | 681712 | 4.09 |
| parts | reuse | 6.32 | 7.43 | 13.75 | 1336 | 4001 | 916024 | 3.58 |
| combined | inline | 1.22 | 2.67 | 3.89 | 1261 | 4015 | 690184 | 3.89 |
| combined | reuse | 2.55 | 3.81 | 6.35 | 1256 | 4005 | 744200 | 3.59 |
| four | emit | 1.27 | 13.09 | 14.36 | 11785 | 5139 | 671208 | 14.36 |
| four | inline | 1.31 | 3.05 | 4.35 | 1493 | 4041 | 738632 | 4.35 |
| four | reuse | 6.32 | 7.76 | 14.08 | 1487 | 4012 | 990232 | 3.75 |
| one | inline | 1.26 | 3.07 | 4.33 | 1558 | 4030 | 791616 | 4.33 |
| one | reuse | 2.64 | 4.23 | 6.87 | 1560 | 4007 | 859072 | 3.88 |
| three | emit | 1.27 | 14.43 | 15.70 | 13030 | 5141 | 725448 | 15.70 |
| three | inline | 1.31 | 3.77 | 5.08 | 2159 | 4073 | 801856 | 5.08 |
| three | reuse | 7.78 | 9.72 | 17.49 | 2209 | 4021 | 1121128 | 4.45 |

The short case edits the fixture down to a 597-byte proof, alongside
522 bytes of maps. The edit case changes the actual `spinBack` reference
to `alternate`, giving 793 bytes. With unchanged map preparation, only
the proof preparation and consumer need renewal. Together those took
5.59 s. The inline route took 3.36 s. Reusing both modules for later
requests saved about 0.47 s per consumer in this sample. Recovering
the full 4.89 s of extra initial preparation at that rate would take
about eleven additional consumers.

The parts and combined cases use the same 1,572 bytes of path syntax
in four files and one concatenation, with two requests per module.
The four case checks the corresponding four row files (1,723 bytes).
The three case adds an alternate assignment and a third query (1,880
bytes). The one case checks two queries after local repair (1,882
bytes). Appending a newline to that input broke inline replay in
3.02 s and prepared replay in 2.56 s. The original line route hit the
depth limit after 4.91 s of checking.

For the combined path file the line proof reached the 200,000 heartbeat
limit at `read0` after 30.86 s and about 13.4 GiB peak RSS. This is
a different declaration from the [older failure](../dependent-elaboration-cases.md#one-large-source-equation-in-a-shared-proof-957).
The benchmark reports these two failures separately and stops on
unexpected errors. No Lean limits were changed.

The initial measurements used a private build of the generator with
the shared helper imported as a root module. The published helper
lives under `Examples`. The original generator outputs for both line
modes, both preparation styles and a prepared script consumer were
compared byte for byte. Module paths, local contention and process
startup affect these figures. Rerun the comparison before relying
on the estimated crossover.
