# Adding operations to a scoped compiler

Use the [direct project](../../../../experiments/expressions/extension/DirectLayer.forms)
as a starting point. To add an operation, supply its arity, the slots it
introduces for each child, a meaning, a compiler action and a proof
relating the two actions. The library combines the signatures and
reuses the old actions and their local laws. The project can name the
compiler it actually installed in the preservation statement.

## What stays the same

[Combined](../../../../experiments/expressions/extension/Combined.lean)
works with a fixed target and comparison from the [draw experiment](draw.md).
A symbol of the joined signature is a tagged old or new symbol.
Arity, slots and actions reduce on that tag. The inclusion acts on syntax
through `OperationMap`. Its naturality is by reduction. Renaming and
substitution for whole expressions follow from the existing map laws.
The symbol names acquire tags even though their behavior is preserved.

`Checked.meaning` applies [an existing interpretation theorem](../../../../Examples/UnaryReadings.lean)
with the old action equation by reduction. `Checked.compile` proves
equality of target results for every old open term, context and slot
assignment by induction, including under binders. This argument needs
no comparison premise on the assignment. In the [tape instance](../../../../experiments/expressions/extension/Kit.lean)
we get equality of assembled terms, hence equality of executions for
any saved stack. Correctness of programs that use new operations
additionally uses the local laws via the original transfer theorem.

Two successive extensions exercise that distinction.

1. [Imprint](../../../../experiments/expressions/extension/Impression.lean)
   runs its second child first. [Compare](../../../../experiments/expressions/extension/Compare.lean)
   transports the ordinary author's syntax from #1108, preserves open
   meaning and commutes with the author's embedding.
   [Installed](../../../../experiments/expressions/extension/Installed.lean)
   checks the project author's version. Its slot count uses a Boolean test
   on naturals. The adapter supplies the two children separately so their
   types reduce at concrete indices, then proves naturality by cases.
   The general extension theorem alone cannot identify two independently
   chosen encodings.
2. [Weave](../../../../experiments/expressions/extension/Weave.lean)
   runs the right child, the left child, then a body with two slots.
   Slot zero gets the left result and slot one the right. Only the
   body contributes output. Its local proof composes two uses of
   `build_ok` and checks lookup across the extra context.
   A separate researcher chose this task and examples after
   `Combined.lean` and `Kit.lean` were frozen. The same implementer
   built all three routes. Review renamed the proof field from `localLaw`
   to `local_law`. The replay restores the original spelling in private
   copies of both frozen files before checking the original digests.

[Select](../../../../experiments/expressions/extension/Select.lean)
checks the two inclusions together. Its `replay_twice` composes the
execution equalities on every old program, input and saved stack. With two draws as sources and
body `x ++ draw ++ y ++ x`, input `0101` produces `1001` with `1`
left over. The program fails on `01`. The general equation sends
`a b c` followed by any suffix to `b c a b` and that suffix. Another
body reads an outer variable after both draws.
[Counterexamples](../../../../experiments/expressions/extension/Refute.lean)
separate a wrong slot count from a changed action of the right type.
Replacing draw by a constant empty word changes the answer on an empty
tape and invalidates the original local compiler law.

## What the author has to write

All three routes import the new operations and their local proofs from Lean.
They start with the frozen project author's tape actions. Each installs
a first extension, embeds four old programs and specializes the general
proof to each. The second layer takes an arbitrary program of the first
layer and includes one application to an already embedded program.

| Source in bytes | First | Second | Extra shared setup |
|---|---:|---:|---:|
| Projected map constructor | 1,702 | 1,151 | 1,560 |
| Direct projections and theorem | 1,719 | 1,159 | 0 |
| Explicit arguments and named equality | 1,589 | 918 | 654 |

[Projection](../../../../experiments/expressions/extension/Projection.forms)
uses the original author's Kids, Template and defineMap with the
signature projections. The map constructor takes an action and a
substitution law. With the tagged sum, applying the old tag gives
the action and reflexivity proves the law. This defines an inclusion
once for any two signatures. Both [imprint](../../../../experiments/expressions/extension/ProjectedLayer.forms)
and [weave](../../../../experiments/expressions/extension/ProjectedSecond.forms)
use it. Their remaining differences from the direct route are import
spellings. This controls for program count and proof obligations.
The adapters alone suffice to build the syntax map without a new host
operation. They supply no relation between compiler actions. Both
clients still apply the general preservation theorem, which works here
because the map reduces to the library inclusion.

The [first](../../../../experiments/expressions/extension/Layer.forms)
and [second](../../../../experiments/expressions/extension/Second.forms)
clients of [Expose](../../../../experiments/expressions/extension/Expose.lean)
use a predicate about the canonical combination. A separate check
relates it to the selected code. The direct version spells out the
assembled terms on both sides, including in the
[second layer](../../../../experiments/expressions/extension/DirectSecond.forms).
Applications infer hidden arguments even though provider inspection
prints them explicitly. Passing all those arguments in source produced
type errors. [Routes](../../../../experiments/expressions/extension/Routes.lean)
checks the whole projected map, both applications and the direct
and convenience routes by reduction. It uses each route's own proof of the
selected comparison. Equality of propositions cannot certify that
two source proofs have the same name or provenance.

Common setup costs 1,741 bytes for the generic library and 1,046
for the tape instance. Operation packages cost 627 and 1,961 bytes.
Use `wc -c *.lean *.forms` in the experiment directory to include
all the separate comparisons and controls. The original
[Legacy](../../../../experiments/expressions/draw/challenge/forms/Legacy.forms)
cost 5,272 bytes for its language embedding, open proof and execution
agreement with examples. It handles a separately authored presentation.
The table measures adoption of a canonical sum and moves work into
shared Lean. It cannot establish an author time saving.

Keep the general theorem and direct projections available. The convenience helpers
save 371 client bytes on this pair, less than their own source. No
route required new syntax or host changes. All three still depend on Lean
for indexed elimination, library implementation and local proofs.

## Replay

From the repository root, run both [draw replays](draw.md) and keep the
two output directories as `base` and `challenge`. Build the shared
interpretation result and run the comparison.

```sh
lake build Examples.UnaryReadings
bash experiments/expressions/extension/replay.sh "$base" "$challenge"
```

The replay builds eight handwritten modules, emits and checks two
three-file projects and one four-file project with a common base.
It compares all three translations of that base with the original
and recompiles the seven additions for the installed comparisons. Inspect the generated Lean and the
`AuthorFile_*.log` files in the printed directory. Use fresh matching
inputs. As in the earlier experiment, checks on the translation leave
the supplied library artifacts within the trust boundary.
