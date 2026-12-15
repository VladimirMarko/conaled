# Run several requests against one project

Use the [ordinary command](entries.md) for a single request or a
new installation. For repeated work on an unchanged project try
the [session experiment](../../../../experiments/expressions/session/session.py).
A resident process checks the selected declarations once and accepts
new data until EOF. Close it on any relevant change. Reopening a
compiled caller in a new process can still reuse old code.

## Try it

Run from the repository root in the project shell with prebuilt
dependencies for [shared draws](draw.md). The full trial builds those
dependencies, runs the controls and prints an evidence directory.

```sh
d=experiments/expressions/session
bash "$d/replay.sh"
```

To use the same providers directly, set `out` to that directory and
run the following.

```sh
lake env bash -eu -c '
  export LEAN_PATH="$1/base:$LEAN_PATH"
  python3 experiments/expressions/session/session.py \
    experiments/expressions/draw/Draw.forms shared twice
' _ "$out" <<'INPUT'
["shared","-","1","01"]
["twice","-","1","01"]
["twice"]
["shared","-","1","10"]
INPUT
```

The first call returns word 00 with one tape cell left. The second
returns 01 with an empty tape. The third lacks its inputs. The last
still works and returns 11 with a zero left. Each response has two
strings, ok and the displayed result or error and a diagnostic.
A bad request leaves the selected entries available. Selection
and build failures stop startup. Use ordinary UTF-8 JSON lines with
escaped control characters. Use trusted, terminating providers
without unsolicited output. This experiment offers no isolation
from provider IO, external effects or divergence.

## What stays fixed

The host reads the root and each dependency once during translation.
Keep sources, search paths, compiled imports and the toolchain stable
during setup. No atomic read across files is assumed. Each requested
entry has an adjacent file named after it with suffix `.expected`.
Supply the full root name followed by the five ordered names used by
the [standalone inspector](../../../../scripts/InspectEntry.lean).
The optional `--translation DIR` compares every expected generated
file, including the order, at startup. Extra files are ignored and
the runner always writes its own temporary files. A changed input
detected by this comparison fails before running any request.
There is no continuous freshness check. The command rejects
`--require-current` as unsupported.

The experiment reuses the existing project translator, isolated
provider checks and separate generated modules. Before prepending
the installation directory, [a lookup](../../../../experiments/expressions/session/Disjoint.lean)
rejects existing compiled modules with the names it would shadow,
including Session. This catches a facade that indirectly imports
a generated name. It can also reject a harmless unused module. It
cannot tell whether an existing provider itself matches its source
or whether something else already shadows an expected import.
Use absolute paths to trusted, coherent libraries and keep them
stable. The working directory changes during compilation.

In the generated runner a Lean command examines the elaborator's
current environment before defining main. It checks the entry
constructor and the five direct constant arguments, using the
standalone inspector's shape test inside the runner. The same
generated module uses the named entry to build a typed dispatch
table. The compiler and the generator linking those names are
trusted. Type parameters come from elaboration. Head equality does
not establish transitive body identity, an independent specification,
the semantics of an external implementation or process isolation.
[The invocation theorem](../../../../experiments/expressions/session/Session.lean)
states that success for a fixed typed entry gives a parsed input
and a result satisfying that entry's specification with exactly
the returned display. The reply theorem applies that result when
decoding succeeds and the first matching table entry is the given
runner. It does not verify generation of the dispatch table,
IO or compiled executable.

With `--reload`, each line starts Lean again over the same compiled
project. The checks run on each request in this mode. An empty
stream runs no entry check. This mode still needs stable imports
across all requests. In either mode, choose a new installation
after editing. Earlier generated text alone cannot recover the
provider versions.

## What repeated use saved

[The comparison](../../../../experiments/expressions/session/compare.py)
runs the four requests above in order, comparing all replies including
the diagnostic. It starts with compiled providers in each case. One
uninterrupted Linux pilot before factoring decoding for the reply
theorem gave the following elapsed seconds, rounded.
The first reply includes setup. Totals include shutdown.

| Mode | Lean invocations | First | Second | Invalid | Last | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Separate inspection and execution | 48 | 14.58 | 14.38 | 14.53 | 14.56 | 58.05 |
| One build with fresh runners | 11 | 7.46 | 1.25 | 1.18 | 1.25 | 11.24 |
| Resident | 8 | 7.48 | <0.001 | <0.001 | <0.001 | 7.58 |

These counts include direct Lean commands in the drivers, excluding
Lake, shell and Python processes. The ordinary driver invokes Lean for
three providers, two generated files and the inspector or executor
on each of eight calls. Each session checks the same three providers
once, checks for module collisions once and builds two generated files
and Session once. It runs the generated source four times or once.
The ordinary inspector checks the requested entry each time in a
different installation from its execution. Both session modes inspect
both selected entries in each runner. Neither timing model charges for
authoring the expected selections or compiling the shared libraries.

The independent calls discard their temporary directories on return.
Each session retained nine files totaling 426,179 bytes after the last
reply, zero after normal exit. This excludes process memory and
existing libraries. The size varies with the build. These are small
requests on one busy machine in fixed order, with no control for
filesystem caches. A rounded zero does not mean free execution. The
measurement rejects a change larger than half a second in the offset
between boot time and the monotonic clock.

## Where reuse ends

[The controls](../../../../experiments/expressions/session/test_session.py)
replace a selected implementation by an equal-valued alias, break a
proof and offer an older translation after a source edit. All three
fail at startup. A sibling introduces a higher-priority instance.
The provider compiled separately still selects the original one.
An indirect collision through a facade fails the search-path check.

Finally we deliberately violate the stability premise by recompiling
a transitive library and its facades under the same names. Both open
modes still answer `soft` on this input. A new installation answers
`changed`. In particular reopening Lean per line does not recompile
the generated provider. With a different implementation, mixing
versions could give other results or fail altogether. See
[#1138](https://github.com/VladimirMarko/conaled/issues/1138) for
the specialization behind a stale compiled caller.

Use the resident command as an experiment for repeated pure queries
during a fixed installation. The fresh runner is useful to isolate
per-process state at additional cost. Discard the entire installation
on build failure or change, correct the inputs and restart. Keep the
ordinary path for one-off checks and separate diagnosis. The evidence
supports sharing within a bounded batch. It gives no freshness
criterion for a persistent service.
