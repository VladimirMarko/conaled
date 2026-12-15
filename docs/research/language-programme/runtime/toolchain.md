# Toolchain assessment for #1056

**Retain a proved specialization for a fixed observation, with conditional admission.** Use a tiny reviewed supplier module built from a closed source template in a fresh directory. Keep the bridge to the actual translation in a separate proof client importing that same module. Compare the absence of replacements in the supplier with one explicit, audited replacement and account for the rest of the executable separately. An imported dependency walk alone cannot certify even this tiny supplier. If the claim concerns how the original interpreter, generated caller, or project entry runs, build and invoke that route separately.

The strongest reason to retain the design is the existing all-input math. At conaled `faf11c5bcb10437de7a06deb5d08c5e962098634`, `experiments/expressions/materialize/Receipt.lean:26–34` supplies the translated result at every stack and both input words. `frontier/Call.lean:5–28` fixes the inputs to 0 and 1 and reduces exact pair agreement to the supplier equation. `scope/Installed.lean:6–10` instead varies both inputs and fixes the saved word. Name which variables are open. Preserving a value does not preserve the operational work of executing the original program.

## A missed edge in a clean build

I ran this isolated probe on Lean 4.35.0, Linux x86-64, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. These are the complete contents of Supply.lean.

```lean
@[noinline] def dropWord (_ : List Bool) := ([] : List Bool)
@[implemented_by dropWord] def good (w : List Bool) := w
def supply (w : List Bool) := w
section
@[local csimp] theorem same : @supply = @good := rfl
@[noinline] def outer (w : List Bool) := supply w
end
theorem ok (w : List Bool) : outer w = w := rfl
#print axioms ok
```

I repeated in a separate directory deleting only `@[local csimp]`. In both, `ok` used no axioms. After ordinary import, `#print outer` showed `fun w => supply w`. Neither outer nor supply had an implemented_by, extern or active csimp selection. In both, querying good directly returned dropWord. Even enumerating these overrides across both entire modules would reveal the same mapping.

| Observation | Local rule | Control |
|---|---|---|
| Imported `#eval outer [true, false]` | `[]` | `[true, false]` |
| Supply.c | outer used a closed value derived from dropWord | outer returned its argument |
| Linked executable with argv words 1 and 0 | `[]` | `[true, false]` |

I used `lean -j1 -o Supply.olean -c Supply.c Supply.lean`, a separate inspector importing Supply and Lean, then `lean -j1 -c Main.c Main.lean` and `leanc -o probe Supply.c Main.c`. Main imported Supply and defined `def main (args : List String) : IO Unit := IO.println (repr (outer (args.map (· == "1"))))`. The local replacement equality was valid. Its target's executable differed from that target's logical value. No mixed generations or stale inputs were needed. A policy rejecting *all* unapproved replacements in the entire small supplier unit catches both variants, at a cost in false rejections.

## Evidence at each stage

Source locations below refer to the installed Lean revision above under `src/lean/`.

* **Elaboration and import.** Compare exact instantiated constants including instance arguments before examining implementation choices. Changing an instance can change the logical body even with identical source syntax. `scripts/InspectEntry.lean:12–19` compares only five direct names. `experiments/expressions/frontier/Load.lean:16–39` walks logical records from pushTail. Neither records implementation edges. `Lean/Compiler/ImplementedByAttr.lean:46–71` checks type and universe compatibility and exposes `Compiler.getImplementedBy?`. Follow the returned name and inspect its dependencies too. `Lean/Attributes.lean:255–321` distinguishes exported and private entries and consults imported entries by module index.
* **Extension state.** In a separate `lean --run` inspector using `importModules ... {}` as in InspectEntry, I recovered good → dropWord and a test extern, but the active csimp map missed even List.append. In ordinary `run_cmd` after importing Lean the map showed List.append → List.appendTR. `Lean/Environment.lean:2428–2449` defaults to `loadExts := false`. Parametric lookups can use module entries directly. Scoped state needs initialization. Prefer ordinary import in a trusted process. This still cannot recover a local rule after its scope closes.
* **Compilation.** `Lean/Compiler/CSimpAttr.lean:18–55,82–89` exposes `(Compiler.CSimp.ext.getState env).map.find? n` with source, target and theorem. `LCNF/ToLCNF.lean:515–538` performs the replacement and `LCNF/Simp/SimpValue.lean:55–64` can then substitute an implementation. Record actual per-caller compilation context or forbid local variation by construction. `Init/Data/List/Basic.lean:591–605` deliberately installs appendTR before the instance. `LCNF/ToDecl.lean:25–27,50–82` also prefers generated unsafe recursion and handles initializers specially. Treat these or unseen bodies as explicit boundaries. A blanket ban across Init would exclude ordinary operations.
* **C externs.** Inspect `Lean.getExternAttrData?` and ordered entries, then `getExternEntryFor` for backend C. `Lean/Compiler/ExternAttr.lean:106–134` selects the first all-backend or matching entry. A symbol-only query misses inline patterns. In another isolated build I used `@[extern c inline "((uint8_t)0)"] def keep (b : Bool) := b` and `@[noinline] def held (b : Bool) := keep b`. The reflexive identity theorem checked. After import `isExtern` was true, `getExternNameFor` returned none, the selected inline pattern was intact, emitted C inserted zero and the linked caller returned false for true. See `LCNF/EmitC.lean:638–666`. Reject unknown, ambiguous or unsupported cases. Even a known symbol needs a trusted definition and linkage.
* **Evaluation and installation.** `Lean/Elab/BuiltinEvalCommand.lean:181–226` compiles an evaluation declaration. `Lean/Compiler/IR/CompilerM.lean:83–154` distinguishes opaque signatures and actual IR entries. Neither an apparent extern in IR nor a missing direct call after specialization identifies final machine behavior. Inspect emitted bodies and initialization through main (`LCNF/EmitC.lean:1084–1140`). `scripts/forms-project.py:121–142` uses `lean --run` for ordinary execution.

## Admission and limits

Fix source, resolved module paths, import order, compiler/options/plugins, generated inputs and resulting IR/C, objects, link inputs, runtime libraries and binary together. Run by exact path with fixed environment. Record bytes or digests, argv, status, stdout and stderr against independent expectations including 11, 10 and empty. Charge extra inspected declarations, mappings, proofs, builds, sizes and invocations. Reject the local-rule probe, inline external and unproved wrong or reversed providers. Admit a named harmless implementation only with an audited open equality and accounted-for implementation dependencies. A checked csimp theorem can replace a manual equality where applicable. Trust remains in compilation, linking, runtime, reader, renderer, IO and stable installation. An executable sample establishes only its observed invocation.

I inspected the pinned sources and ran the standalone probes above. I did not build the scoped client, measure timings, inspect linked library internals or reproduce #1138. I relied on the supplied fixed-installation assumption and issue record. Exposure was the shared brief, issue, inherited coordination history and existing repository reports. I had no involvement in this candidate and saw no other current assessment.
