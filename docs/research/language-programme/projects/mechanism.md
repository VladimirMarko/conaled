# Why an imported caller changes a fresh call

In the [#1138 reproducer](https://github.com/VladimirMarko/conaled/issues/1138#issuecomment-7738727491),
`rfl` accepts the changed result while a fresh `#eval` can call
`act._at_.selected.spec_0` from the old client. The distinction survives
a process restart. The following source trace applies to Lean 4.35.0
(`eb6cafb7`) and files without a `module` header.

## What the caller saves

Lean writes [kernel constants and extension entries](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Environment.lean#L1859-L1886)
together in [one private-level `.olean`](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Environment.lean#L1902-L1918).
These entries include [interpreter IR](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Compiler/IR/CompilerM.lean#L83-L117)
and a [persistent map from expressions to specialization names](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Compiler/LCNF/Specialize.lean#L20-L45).

The provider supplies [parameter classifications](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Compiler/LCNF/SpecInfo.lean#L195-L230).
A ground argument of ordinary class type can [trigger specialization](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Compiler/LCNF/Specialize.lean#L253-L261)
even with explicit passing. Lean checks [the argument type](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Compiler/LCNF/Types.lean#L336-L343).
For the plain `String → String` parameter, [bare `@[specialize]`](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Compiler/LCNF/SpecInfo.lean#L263-L277)
enables higher-order specialization. `@[nospecialize]` disables these triggers.
`@[noinline]` controls [a separate simplifier decision](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Compiler/LCNF/Simp/InlineCandidate.lean#L91-L109).
[Simplification runs before and after specialization](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Compiler/LCNF/Passes.lean#L96-L116),
so a caller can also retain an inlined body without any cache hit.

The compiler [builds and looks up a key](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Compiler/LCNF/Specialize.lean#L399-L446)
from the callee name, universe arguments and selected arguments,
[expanding local dependencies and normalizing the expression](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Compiler/LCNF/Specialize.lean#L288-L301).
Changing the string literal inside the callee leaves this key intact.
A hit rewrites the call to the saved name. A miss specializes the
current body and records a [name derived from the callee, caller and index](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Compiler/LCNF/Specialize.lean#L312-L318).
Rebuilding can therefore change code under the same name.

## Which client wins

Two orders matter. With no explicit artifact map, Lean [looks up the module](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Environment.lean#L2079-L2085)
using the [first matching package root](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Util/Path.lean#L58-L72).
An earlier directory can shadow a later one even if the desired submodule is absent.

For distinct modules, Lean [visits imports in order and appends each new module after its dependencies](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Environment.lean#L2178-L2239).
It [retains module order](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Environment.lean#L2313-L2321),
[places entries by module index](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Environment.lean#L1932-L1950)
and [calls each import initializer](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Environment.lean#L1982-L1990).
The specialization map uses [nested left folds](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/EnvExtension.lean#L20-L21)
with [hash map insertion](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Data/SMap.lean#L36-L62).
Thus the [last insertion for an equal key wins](https://github.com/leanprover/lean4/blob/v4.35.0/src/Std/Data/HashMap/Lemmas.lean#L264-L272).
This predicts the observed reversal between independent clients `Earlier`
and `Later` for a fresh direct call. Already compiled calls keep their own choices.
Repeating an import does not move its first occurrence.

## Where execution branches

[`#eval` compiles a private definition](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Elab/BuiltinEvalCommand.lean#L86-L106)
and [evaluates it](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Elab/BuiltinEvalCommand.lean#L224-L233).
Both this operation and `lean --run` [enter the interpreter](https://github.com/leanprover/lean4/blob/v4.35.0/src/library/ir_interpreter.cpp#L1160-L1184),
which can use [IR from the defining module](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Compiler/IR/CompilerM.lean#L145-L154)
or [native symbols visible to the process](https://github.com/leanprover/lean4/blob/v4.35.0/src/library/ir_interpreter.cpp#L826-L878).
The [compiler produces IR after specialization](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Compiler/LCNF/Main.lean#L191-L212).
[`lean -c`](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Shell.lean#L553-L567)
emits [the module's optimized impure declarations](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Compiler/LCNF/EmitC.lean#L1186-L1187).
Consequently interpreted and linked executions can agree on a stale choice.
The source explains how that can happen. Identifying a particular native
body also requires evidence of the objects and symbols actually used.
