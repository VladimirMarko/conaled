# A named cursor across two queue layouts

For [#906](https://github.com/VladimirMarko/conaled/issues/906), reuse the
existing categorical compiler and FIFO signature. Give rotation one
atomic interpretation on cursors. Decomposing it into two cursor edits
changes the answer at the end of a nonempty queue.

## Try the change

Run from the repository development shell with the pinned Lean toolchain.

```sh
lake build Examples.CursorLayouts
out=$(mktemp -d)
lake env lean --run scripts/NamedCursor.lean \
  input q 3,7,8,7 at 2 let r rotate q return r > "$out/Run.lean"
cat "$out/Run.lean"
lake env lean -EhasSorry "$out/Run.lean"
python3 scripts/test-named-cursor.py
```

Both answers in the emitted theorem are `([7, 8, 7, 3], 2)`.
Change the position of just the first answer to 0. The value at that
position is still 7 and the queue is unchanged. Lean rejects the new
equation. [The tests](../../../scripts/test-named-cursor.py) perform
this edit, check the empty queue and shadowing and exercise scope and
bound errors.

Supply the queue as comma-separated natural numbers or `'[]'` and the
zero-based position after `at`. The position may equal the queue length.
Each `let NAME OP QUEUE` introduces a queue in the rest of the program.
Use `rotate`, `drop` or `push:N` as the operation. Finish with `return NAME`.
The right side sees the previous scope. For example,

```sh
lake env lean --run scripts/NamedCursor.lean \
  input q 3,7,8,7 at 4 let r rotate q let q drop r let r push:5 q return r
```

Rotation keeps position 4. Deletion clips it to 3. Appending 5 leaves
it at 3 in `[8,7,3,5]`. Contrast rotating by deleting and appending the
head **on the cursor itself**. That would clip 4 to 3 during rotation
alone. The two versions have the same final queue.

## Author obligations

1. **Specify the position.** Reuse the
   [cursor extension](../../../Applications/Sequences/CursorExtension.lean)
   with a selected element of `Fin (size q + 1)`. Rotation preserves the
   ordinal. It can change which element is at that ordinal. The separate
   [occurrence question](https://github.com/VladimirMarko/conaled/issues/921)
   asks for the same surviving occurrence across edits.
2. **Supply models and laws.** The list model counts elements.
   The symmetric-list runtime counts both physical segments.
   [The original example](../../../Examples/SemanticTypeExtension.lean)
   proves those counts agree on related queues. Reuse its relation,
   FIFO simulation and clipping rule. The example encodes the input
   as `([3,7,8],[7])` and `([3],[7,8,7])`. Empty and short inputs
   need not have distinct layouts.
3. **Combine the extensions.** The earlier
   [rotation](../../../Applications/Sequences/FIFOExtension.lean)
   is already compatible with arbitrary FIFO simulations.
   [CursorRotation](../../../Applications/Sequences/CursorRotation.lean)
   applies that result to the underlying queues, then uses
   `resize_related` once. The list length proof discharges the
   minimum in `turn_position`. In particular `rotate_preserves`
   retains every legal ordinal, including the end.
4. **Compile.** The [frontend](../../../Examples/NamedCursor.lean)
   reuses numeric and identifier checks from [named choices](named-choices.md).
   It resolves queue names to typed variables in the existing simply
   typed calculus. Each binding becomes a real let. The author supplies
   a runtime implementation and relation proof for both primitive
   cases. The existing relational target then covers arbitrary typed
   terms from one input queue to a queue. The source base type denotes
   a cursor in the host. No compiler primitive or general dependent
   source type former was added.
5. **Check the full observation.** `execute_selected` compares actual finite
   indices by transporting along the size equality. The [layout client](../../../Examples/CursorLayouts.lean)
   specializes it to both encodings. `reject_reset` distinguishes the
   two 7s even though looking up the value cannot. The [command](../../../scripts/NamedCursor.lean)
   evaluates both compiled functions. The printed proof rewrites both
   results to the independent list semantics and computes the answer
   for the given tokens. Parsing defines token meaning. The printer,
   process execution and runtime compiler are outside the kernel proof.
   Large concrete reductions may hit Lean's normal checking limits.

## What did proof recovery save?

**Setup and repairs.** Reuse the original four FIFO simulation fields,
the size admission proof and the cursor update law. The new primitive
package has two compatibility cases. Commands use the existing step
square. Rotation needs one derived compatibility proof, `turn_related`.
The extra observation that rotation fixes the ordinal needs one more
law, `turn_position`, using length preservation. Loading the two layouts
takes two representation cases and one shared position transport.
There are no additional laws per source let or command.

One attempted implementation of the primitive package used
`impl := meaning a size`. Lean expected the representation assigned by
the relational encoding at arbitrary source and target types. The
ordinary value interpretation did not reduce to that representation
at unknown types. One repair matched on the primitive, exposing the
base types in both branches. This left the laws unchanged. The three
incremental CLI tests first exposed a missing command, unsupported edits
and missing empty input syntax. Each required a frontend addition.

For a rotation followed by any command word, `direct_related` combines
the rotation proof with `direct_run`, which inducts over the word.
`matches_direct` uses the existing evaluation law for an open FIFO word
to compare this direct result with compiled execution. The conclusion
compares contents and ordinal, allowing distinct physical layouts.
For general typed programs the primitive obligations and compiler
theorem replace a new syntax induction.

The [#869 experiment](inference.md) can also recover the selected
position. Run these commands from the repository root.

```sh
out=$(mktemp -d)
src=experiments/recovery-search
lake env lean -EhasSorry -o "$out/Discovery.olean" "$src/Discovery.lean"
lake env bash -c 'LEAN_PATH="$1:$LEAN_PATH" lean -EhasSorry --run "$2/Cursor.lean"' \
  _ "$out" "$src" > "$out/Selected.lean"
lake env lean -EhasSorry "$out/Selected.lean"
```

The [recipe](../../../experiments/recovery-search/Cursor.lean) needs
four rules, the size law and the request. It assembles load relatedness,
compiled preservation and selected transport. Removing the law leaves
two uses pending. This client already has a short helper. The direct
`transport` proof applies `execute_selected` to the simulation, size law,
term and loaded input evidence. Both approaches need the underlying
simulation, size proof and new primitive compatibility. Prefer that
direct call. The new mathematical work was identifying the correct
update boundary, which search over the available lemmas did not supply.
