# Which proof and which program did the author select?

Run this from the repository root in the development shell.

```sh
d=experiments/expressions
out=$(mktemp -d)
bash "$d/correspondence/check.sh" "$d/scope/words.forms" "$out/first"
bash "$d/correspondence/check.sh" "$d/scope/challenge/after.forms" "$out/second"
```

Expect 53 declarations with a single pass and 61 with two passes.
Each command takes the actual source, generates and builds a project,
compares the installed declarations against an independent reading,
checks the selected lowering in Lean and runs that program on 0 and 1
with 11 under the answer. See `live/Project.lean`, `live/Choice.lean`
and `live/Client.log` under the specified new directory. An optional
third argument supplies an existing Lean translation for comparison.
Use trusted files and a clean development environment. This command
executes Lean code before comparison.

[Ordinary compilation](scopes.md) remains available. It has no
dependency on the validator, an editor or incremental processing.

## Decision and alternatives

Three agents worked separately from a [common brief](../../../experiments/expressions/correspondence/brief.md)
with [#1021](https://github.com/VladimirMarko/conaled/issues/1021)
at efa7e300. Their initial reports are preserved.

* [Contract](../../../experiments/expressions/correspondence/contract.md)
  demonstrates that proof equality and even an independently correct
  execution can survive redirection of a selected proof.
* [Practice](../../../experiments/expressions/correspondence/practice.md)
  found that all 114 authored declarations admit the same structural
  projection. A strict comparison of every imported theorem body
  rejected a library theorem against itself because of metadata.
* [Alternatives](../../../experiments/expressions/correspondence/alternatives.md)
  proposes letting a parser supply evidence of token boundaries and
  grouping. This would be particularly useful if obtaining a reading
  required search. The checker would still have to enforce maximal
  words, every delimiter and complete consumption. For these two files
  an independent deterministic reader handles grouping with a stack.
  It avoids a second evidence format. There is no measured speed
  comparison with a parser supplying witnesses.

Use validation of the installed output for this experiment. A verified
emitter could reuse the resolution proof in the forward direction.
Proving a printer correct would still leave the question of which
terms reached Lean after elaboration. Generating and installing kernel
terms directly would change the producer and the responsibility for
universe instantiation. Leave that option open. These assessments used
the same project and tools. They establish no diversity of models.

## Acceptance boundary

1. The [reader](../../../experiments/expressions/correspondence/Reader.lean)
   starts at a byte array, decodes UTF-8 and admits ASCII identifiers
   starting with a letter and continuing with letters or digits.
   Spaces, tabs, LF and CR separate words. Parentheses delimit groups.
   It consumes all groups. It admits use lists, sequential definitions,
   proofs, applications, annotated functions and dependent products.
   Each parameter type and each declaration type and body has a term
   recursion budget of 128. This is a bounded language specification.
   The Python scanner accepts additional whitespace. The embedded
   source marker has no role in choosing the expected program.
2. [Resolution](../../../experiments/expressions/correspondence/Source.lean)
   checks a parameter type in the preceding context. Its name enters
   scope for later types and the body. A declaration becomes available
   only after its own check. For example, the type of z in `verified`
   reaches k past two word arguments. In `finish` the older slot t
   instead occurs under an explicit application of `outer`. Keep both
   the de Bruijn indices and the ordered application tree.
3. `resolve_sound` and `Resolves.complete` relate the executable lookup
   to an inductive judgment under distinct local names.
   `Reflects.unique` fixes every occurrence in the projected body,
   including repeated proof references. The shared
   [core projection](../../../SquareKit/Internal/CoreSyntax.lean)
   forgets local binder names, retaining default binder information,
   constants, levels, applications and variable indices. The supported
   instantiation of `splitBit` is at level zero. Other references take
   no levels. Unexpected inserted arguments fail comparison.
4. The [driver](../../../experiments/expressions/correspondence/Check.lean)
   loads the reference expression library before adding the candidate
   directory to the search path. It compares every requested import,
   including unused ones. For definitions it checks the complete
   supported record with the [graph comparator](../../../SquareKit/Internal/GraphArtifactEquality.lean).
   For imported theorems it compares name, level parameters and type,
   relying on the audited library for the proof. This explicitly covers
   `transfer`, whose proof contains unsupported metadata. The underlying
   dependency closure must stay pinned. An implementation change in a
   helper behind an unchanged wrapper can escape this check.
5. `firstError_sound` accounts for every source declaration against
   the supplied environments. For authored entries it requires a
   monomorphic singleton declaration of the right name and kind, safe
   definitions, a matching type and a matching explicit body. Two
   parameterless `compute` commands in the second project ask Lean
   to find a proof. Check their statements and rely on kernel checking
   for the generated proofs. The other 112 bodies have explicit source
   syntax. No claim is made about unrequested helper declarations,
   the order of installation or execution of an unused `#check`.

## From references to meaning

The executable claim is deliberately smaller. `check_sound` gives
correspondence and identifies a source pattern. The two patterns are
explicit definitions of the selected slots, weakening, example and
action, including `emitBoth` for two passes. They also fix the
lowering and the order of inputs to `run`. They require those named
definitions to occur in the checked file. Whitespace is immaterial.
Even renaming a parameter in one of the pattern definitions may put
the file outside this recognizer. Other declarations are structurally
checked. The recognizer by itself says nothing about the meaning of
a helper behind a familiar name.

The [client](../../../experiments/expressions/correspondence/Client.lean)
assigns a mathematical expression to each pattern. On the first it
computes t then u and returns their concatenation in the order u, t.
On the second it runs the inner computation at x and then at the first
result. This is an independent specification of two particular programs.
It uses neither the author's fold nor the author's expected answer.
Instantiating the operation with a binary call gives an open term.
Instantiating it with list append gives the desired word.

The client uses root-qualified names for the checked declarations,
checker and library so a helper in its namespace cannot redirect a
short name. In each module the kernel checks `lowering` by reduction against the
actual `user_lower user_example`. The execution proof rewrites the
actual `user_run` and applies the existing compiler theorem. All input
words and every typed stack tail are quantified after selecting the
code. A change to helpers that breaks this equality fails even if the
pattern still matches. This supplies a concrete interpretation for
these samples. We have no general interpretation of arbitrary dependent
Lean expressions.

`correspondence` combines structural success with this execution result
conditional on the host passing the same choice to the client.
The driver evaluates the proved checker and writes the selected tag.
A [separate kernel replay](materialize.md) now proves that evaluation
for the first project on captured inputs. The shared tokenizer uses a
character scan to make this possible. The runtime route here continues
to depend on file selection and IO,
the loaded environments, elaboration and kernel checking of the actual
declarations, the evaluated checker, the choice file, stable artifacts
between stages and the runtime. Use a fresh output directory. A stale
or substituted object could invalidate the connection. The proof audit
checks logical dependencies. It cannot attest these external steps.

## Faults and costs

```sh
bash experiments/expressions/correspondence/replay.sh
```

The [replay](../../../experiments/expressions/correspondence/replay.sh)
retains all scripts' output in the directory printed at startup.
Each translation fault below first passes Lean. The diagnostic names
the first affected declaration. It does not locate the individual token.

| Perturbation | Preserved | Observation |
|---|---|---|
| Replace one reflexive witness with a chain | Proposition and answer | Reject at reads. Accept when the author chooses that chain. |
| Select u twice and adjust the answer | Typing and general preservation | Reject at finish against the original bytes. |
| Redirect x to y in program and answer | Embedded source marker and all generated proofs | Reject at rhsOfU. |
| Replace the imported zero by id applied to zero | Name, type and reduction | Reject at nilIndex. |
| Prepend space, tab, CR and LF | Resolved declarations | Accept even with the original source marker. Byte replay remains a separate test. |
| Swap inputs in run and adapt its callers, then supply a helper with the old behavior | All authored proofs | Reject the unsupported source plan. A helper with the same short name leaves a correct client usable. |
| Supply the other choice to the client | Original authored proofs | Kernel rejects the lowering equality. |

One local run before those name collision changes on Lean 4.35.0 with built imports gave these wall times
in seconds. Each invocation includes process startup. The two projects
used fresh object files, one Lean thread and the same development shell.
The measurements overlapped another replay. They exclude Lake setup,
audit and the original library build.

| Project | Build support | Emit | Build project | Read environments and validate | Build choice and client |
|---|---:|---:|---:|---:|---:|
| Once | 1.84 | 0.030 | 1.40 | 5.09 | 1.74 |
| Twice | 1.83 | 0.024 | 1.57 | 5.06 | 1.86 |

The initial replay took 68 seconds before adding the two name collision
controls and requiring the lowering and run patterns. Compiling the checker
support anew and loading the environments are real costs. Keep this
optional for development. Cache only with a justified dependency key.
The [editing and repair study](../style-repair.md) and
[linked histories](../linked-repair.md) separate formatting, resolution,
lowering and later observations. Here a different proof can invalidate
fidelity while leaving executable code unchanged. Occurrence identity
through moves, transitive environment integrity and replayable evidence
for capture remain separate questions.
