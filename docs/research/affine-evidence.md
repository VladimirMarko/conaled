# From an affine source to the circuit that runs

The [source inventory and decision](source-evidence-decision.md#existing-implementation-and-exact-gaps)
records the alternatives considered for #489. The implementation uses
[FirstOrder](../../FirstOrder.lean) with [three primitives](../../Applications/Circuits/Affine.lean)
and two [worked clients](../../Examples/AffineEvidence.lean).

## Supplying evidence

In `Examples.AffineEvidence`, take the declaration `repeated` whose second
component adds q three times. These two expressions both have type
`Receipt (request repeated) (compiled 3)`.

```lean
nativeReceipt (bindSource alternate)
finiteReceipt (bindSource alternate) accepted
```

The first uses a distributivity proof for the step. The second consumes
the checked equation for `table`. Both require `alternate`, the correspondence
of this exact declaration to the typed term. Replace it by `pure_source`
to use D directly. The initialized source uses `source_seed` and `source_step`.
The coefficient, modulus, addition, output phase, binder order and selected
converters occur in the definitions referenced by those theorem types.
Lean checks the declarations and their dependencies in the current environment.
There is no theorem lookup by name, cache or external proof importer.

Use `executeInputs` on raw naturals. It traverses `parseInput` before
executing any step. A raw 16 fails. Use `Receipt.run_ok` for already
validated inputs only. A numeral at type Fin 4 can silently wrap to zero.
Each tick computes x+d and y+3d from the old pair, then emits the new y. Starting
at zero, inputs [3,3] give [9,2] and (6,2). The target keeps only q=6.
The proof uses [run_related](../../Applications/Progress/Reactive.lean) with
the full graph of D. It starts at this executor's seed and provides no
operation for transferring live state to another executor. The encoder
is first projection. Its inverse law on arbitrary pairs requires the
invariant, which fails at (0,1).

## What is checked

Explicit callers use `execute_compile` without quoting a host function.
Products, unit, projections and nonrecursive lets are inherited from Term.
`integer_compile` first reduces arbitrary integers modulo 16 into BitVec 4.
The proof proceeds over open environments including let extensions.
`execute_subst` uses capture-avoiding simultaneous substitution. The wire
equivalence acts recursively on pairs in the actual context order. Its
inverse decodes the result of Circuit.execute. A coefficient must lie in 0–15. Use `coefficient` to validate raw integers
before repeated word addition. Exact intermediate bounds and integer order
are lost here, as the collision of zero and sixteen illustrates.

The finite format has two independent optional values per four-bit key.
A key has exactly one slot in each function. Duplicate keys, out-of-domain
keys and malformed values are unrepresentable. Missing slots fail. For
each of 16 keys the checker compares the pure slot with the original typed
evaluation and the actual circuit, checks the relation slot against D,
and compares all four source transitions with the actual body and decoded
successor. The seed is evaluated separately. The proof of `accepted` rewrites
execution by compiler correctness and reduces the remaining finite equations
in the kernel. It never uses the native simulation. Table producers need
only provide data. Compiled evaluation of this Boolean alone carries no
kernel guarantee.

Use `select` on a submission, format and raw inputs. It rejects unsupported
operations, missing bindings and unknown formats. Only a bound submission
can fall back to the original implementation. Use `diagnose` for missing data, seed, pure output, relation or step failure.
For example a body emitting twice the updated register fails at q=0,d=1.
A missing or failed optimization proof leaves `baseline` and its checked
seed available for a bound source. Missing correspondence, encoder or
decoder prevents construction of a receipt even if a table passes.
Other formats require a separate checker. Neither failure proves arbitrary
realization impossible.

The execution interface accepts only Op terms. Reject variable products,
saturation, effects, recursion, oracle dependencies without executable
realizations and other moduli at source selection. None has a constructor
or an unchecked fallback. Mathematical functions may still be studied
separately. A checked correspondence to a supported implementation supplies
an explicit realization. No automatic inspection of arbitrary Lean code
is claimed. Model validity does not reconstruct source proofs or extract
computable data from existence. Changing the kernel, serializing or loading
artifacts, or running extracted code requires its own trust argument.
The claims cover evaluator results only. Memory, latency, hardware and
environment guarantees require separate evidence.
