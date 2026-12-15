# Checking universe choices at each reference

Two functions in the [trial library](../../../../experiments/expressions/universe/Library.lean)
return their argument after lifting it and projecting back down.
They are equal by reflexivity. One uses `viaLift.{0,0}`, the other
`viaLift.{0,1}`. The second level governs an intermediate type and
does not occur in the public signature. A client checking which
operation was installed can care about that difference even when an
ordinary consumer cannot tell the functions apart.

Keep the simple name-based reader for clients that fit it. Support
explicit choices where important and derive the routine ones in a
separate check where the signature justifies a prediction. The experiment
does not commit the language to Lean's universe hierarchy, spelling or
inference algorithm.

## Three designs, one comparison

The [brief](brief.md) proposed a separate list of paths. All three
independent assessments identified duplicated parameter types.
The [contract review](contract.md) emphasized ordered vectors and full
expression comparison. The [author review](author.md) suggested
inserting an unused binder and reversing the arguments of a product.
The [alternatives review](alternatives.md) distinguished predicting a
choice from directing elaboration, and proposed a nested two-level call.
We implemented these controls. We kept paths for reporting, and moved
each explicit choice to the reference that owns it.

* **Explicit.** In [direct.forms](../../../../experiments/expressions/universe/direct.forms)
  `pickAtSL` is a word for the reference to `pickAt` at 0 then 1.
  The [emitter](../../../../experiments/expressions/universe/emit.py)
  prints ordinary declarations and rewrites those imported names to
  qualified Lean constants with explicit arguments. The
  [checker](../../../../experiments/expressions/universe/Check.lean)
  independently assigns the names and vectors to the resolved syntax.
  This finite vocabulary has a cost per supported combination.
  It makes no new wrapper declaration.
* **Named adapters.** Use the original printer and a library containing
  the specializations. The old correspondence check accepts these
  monomorphic references. A [separate check](../../../../experiments/expressions/universe/Specialize.lean)
  inspects the six adapters, including their delegated names and level
  vectors. The large adapter calls the same polymorphic eliminator as
  the small one. The prior `noCases` has the large interface but
  implements empty matching separately.
* **Bounded reconstruction.** Use the original printer and unspecialized
  names. Lean infers its own levels. A separate traversal of the
  resolved source predicts them from binder domains. For a type variable
  declared Small or Large it predicts 0 or 1. For the literal Small
  itself it predicts 1. The eliminator rule goes under the family
  lambda. Product and selection take the first two type arguments in
  order. Prediction has no access to the installed body. It declines
  the unconstrained lift. It does not check typing or unfold arbitrary
  aliases.

The [variant generator](../../../../experiments/expressions/universe/variants.py)
holds the six declarations fixed apart from name choices and imports.
With these spellings the explicit source costs 620 bytes, the adapter
source 608 and the inferred one 596. These counts include the use lists,
exclude the library and checker and measure no authoring time. The two
ordinary variants change the imported support module to make the trial
exports available. The original [rules example](../rules.md) still
exercises the former reader limitation.

## What survives installation

The [reader](../../../../experiments/expressions/universe/Read.lean)
keeps the [existing parser and name resolution](../../../../experiments/expressions/correspondence/Source.lean).
In explicit mode the extra words are reserved import choices for this
experiment. Base and live environments must agree on each target under
the earlier pinning policy. The reader checks declaration headers and
compares both full types and full values, including binder indices.
It accepts explicit bodies only. It does not require every declaration
in the environment to occur in the file. Capturing the environments,
matching them to a build, interpreting library signatures and checking
the declarations remain host responsibilities.

For a term field, `checked` recovers the resolution and the exact
requested syntax in the projection of the installed expression.
`unique` gives equality of these projections for a fixed deterministic
request, source and global environment. It does not equate arbitrary
requests. Binder names disappear in the projection. The host loop
over declarations and the diagnostic rendering have no corresponding
kernel theorem here.

The ten reported sites agree for explicit and reconstructed choices.
The two eliminators use 0 and 1. The product occurs twice in the source
of carry and three times after installation. The parameter type appears
both in a forall and in a lambda. In move, the additional parameter
changes the paths. Reversing the product changes both source choices
and all three installed vectors, without any manual path edits. The
nested selection uses 0 then 1 on the outside and 1 then 0 inside.
Swapping these instructions in the expectation preserves arity,
maximum and level multiset. The outer call fails exact comparison.

Two further controls actually compile changed modules. Replacing
the small eliminator with its wrapper preserves the result and fails
the name check. Replacing just the second lift's vector by the first
one fails the level check. These changes are to the installed code
while the requested source stays fixed. Successful typing or equal
results cannot certify either selection.

## Two kinds of substitution

[CoreSymbols](../../../../SquareKit/Internal/CoreSymbols.lean) maps
sorts and constants with their ordered level arguments. The map
commutes with renaming, simultaneous term substitution and single
instantiation under binders. It also composes. Arbitrary changes
to constants need a separate typing argument.

For simultaneous structural replacement of universe parameters,
`HasType.replaceLevels` preserves every rule of the bounded
[typing relation](../../../../SquareKit/Internal/CoreTyping.lean).
The parameter assignment is applied once, keeping the raw level
constructors. On the captured body of swapped, the structural map
using Lean's own level operation also agrees with host expression
instantiation on the three sampled vectors. Supplying 0 then 1
reaches the selected operation as 1 then 0. The all-zero case
alone conceals this reversal.

The [pi example](../../../../Examples/LevelChoices.lean) separates
the two operations. Consider the type ∀ A : Sort u, A. Its result
level in the bounded judgment is imax (u + 1) u. Structural replacement
of u by zero gives imax 1 0. Lean's executable instantiation gave 0
and reported these levels equivalent. `no_conversion` rules out
assigning the simplified result directly in this particular judgment,
whose pi rule retains the constructor. `simplified_result` applies
to any map with the two stated outputs. The host outputs are observed
in the replay. This is a limitation of the raw judgment. It poses
no contradiction for Lean's own type checker.

## Replay

Run `bash experiments/expressions/universe/replay.sh` in the project
shell. Keep the printed directory for the generated sources, installed
modules and logs. The old bit specialization is checked independently.
The two deliberately changed modules must compile and fail comparison.
The other rejections exercise swapped expectations and unavailable
reconstruction.

Also run `bash experiments/expressions/rules/replay.sh` for the original
interface. It checks the wrong-level noCases rejection and the previous
reader failure at atSmall. It separately exercises an inlined proof
whose installed head is a generated auxiliary. This experiment neither
expands such auxiliaries nor treats level correction as a reason to
accept that proof. The earlier [auxiliary study](../reuse/elab.md)
covers that problem.
