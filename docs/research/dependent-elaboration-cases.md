# Dependent elaboration cases

[#834](https://github.com/VladimirMarko/conaled/issues/834) tracks these cases
under [#235](https://github.com/VladimirMarko/conaled/issues/235), coordinating
the language work in [#36](https://github.com/VladimirMarko/conaled/issues/36).
The record starts with failures encountered during #805 on 2026-12-11.
It separates reproducible tactic failures from larger resource observations and
from proposed language improvements. It does not establish a Lean defect or a
mathematical obstruction.

Use this alongside the
[elaboration resource policy](../language-direction.md#elaboration-resource-budgets),
[representable-client measurements](representable-elaboration-costs.md) and
[canonical-inverse study](canonical-inverse-costs.md). Those studies retain
other consumers and their distinct budgets and outcomes.

## Reproduced dependent rewrite failure

The following complete file fails on Lean `v4.35.0`, with Mathlib revision
`56a005855ea17e0b0958f73ec801ae140b0a1679`. It imports only Mathlib. The same
mathematical statement passes with the replacement proof below.

```lean
import Mathlib.Tactic.CategoryTheory.BicategoryCoherence
set_option autoImplicit false
set_option warningAsError true
open CategoryTheory Bicategory
variable {B : Type} [Bicategory B]
example {b : B} {u : b ⟶ b} (e : u = 𝟙 b) :
    (λ_ u).symm ≪≫ whiskerRightIso (eqToIso e).symm u =
      (ρ_ u).symm ≪≫ whiskerLeftIso u (eqToIso e).symm := by
  rw [e]
```

Save it as `DependentRewrite.lean` outside the project source tree and run,
from a checkout with the pinned development environment and Mathlib artifacts:

```sh
direnv exec . lake env lean -EhasSorry -j1 /path/to/DependentRewrite.lean
```

The failing version exits 1. Its diagnostic says `motive is not type correct`:
rewriting abstracts `u` to `_a` but leaves `e : u = 𝟙 b` where
`eqToIso` now requires `_a = 𝟙 b`. This is a dependent tactic-motive problem;
it is not heartbeat exhaustion. Lean's diagnostic already explains the
mismatch and suggests occurrence control, `simp` or `conv`.

Replace only `rw [e]` with this proof, retaining the same statement and imports:

```lean
  subst u
  apply Iso.ext
  dsimp [whiskerRightIso, whiskerLeftIso]
  simp only [id_whiskerRight, whiskerLeft_id, Category.comp_id]
  exact congrArg Iso.inv (Iso.ext unitors_equal)
```

This version exits 0 at default resource limits. Equality elimination changes
the dependent context together; the remaining equation follows from the usual
bicategory unit law. No strictness, uniqueness of two-cells or stronger axiom
was added. This is a minimized case from the identity-extension work, not a
reproducer for the larger timeout below.

## Larger #805 observations

These are historical observations. The controlled comparison below adds a
portable target-face reproducer.
The working checkout was based on
`41d2b49d248db48e0bcd850198311315fde2997e`; its external trials used the same
Lean/Mathlib pins as above and `lean -EhasSorry -j1`. The #805 constructions
were still unpublished when this record was written. The private trial names
and hashes identify evidence for recovery; they are not repository paths a
fresh checkout can run. #834 owns extracting durable minimized cases before
using these observations to justify a compiler or language change.

| Obligation and observed failure | Successful approach | What remains unestablished |
| --- | --- | --- |
| Evaluate a global composite pair modification at an object. In `GlobalPairResolved-r9.log`, evaluation of the target face reached a deterministic `whnf` timeout at 200,000 heartbeats after its statement, local definitions, equality-isomorphism evaluations and rebasing evaluations had elaborated. | Shallow component lemmas for equality transport and rebasing, then typed `congrArg`/`congrArg₂` assembly. `GlobalPairResolvedComplete.lean` passed at default limits and proved equality with the intended normalized component formula for arbitrary pair data. | No minimized resource reproducer, profiler attribution, asymptotic result or general speedup measurement. Composite triple compatibility was not proved by this result. |
| Extend strict-chain data by identity arrows. Whole-formula simplification left dependent casts and endpoint conversions; an attempted `generalize` failed with an ill-typed result in `strict-chain-extension-r8.log`. | Separate generic equality-transport and mixed-unit coherence lemmas; eliminate their equality witnesses before using the bicategory laws. `StrictChainExtensionTrial.lean`, checked in round 12, constructs a genuine pseudofunctor in an arbitrary small bicategory. | This alone is not the full cone/local-system comparison, independent descent or the completion mapping theorem. The failed `generalize` is not a measured resource failure. |

The successful global-pair source has SHA-256
`6fb67d7b0d65010c5419e58822ce852b79597fece85f28719512b8cbe5d2b6a5`.
Its printed theorem axioms were `propext`, `Classical.choice` and `Quot.sound`.
Its constructor is the component-preserving normalization variant; equality
with an earlier experimental constructor was not claimed. This matters when
comparing failed and successful approaches: the record is not an unchanged-
implementation performance comparison.

The observed cost was extra proof decomposition and caller-visible transport
work. No controlled author-time, token, CPU, wall-time or memory comparison was
collected for these cases. Round numbers identify local attempts, not a complete
count of author effort. Raising limits was not tested in these particular
checks; the existing policy permits justified local budget experiments.
Default-limit success does not establish an optimal budget or abstraction.

## Comparing the two-point triangle

In [`IndexedMap.TwoPoint.arrow`](../../SquareKit/FiniteOverlap/TwoPoint.lean)
the left triangle of an indexed transformation has to agree with the left
chain of the old four-object presentation. Both use the same pasting
operations. Substituting the indexed proof directly exhausted the default
200000 heartbeats at `isDefEq` on Lean 4.35.0 with Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

To reproduce, save the [original file](https://github.com/VladimirMarko/conaled/blob/21ee3ebeb8a550c30a12c27ea74a6f1469ef22cc/SquareKit/FiniteOverlap/TwoPoint.lean)
as `Unreduced.lean`. In `def arrow`, replace
the whole `leftCoherence` field up to the start of `rightCoherence` with
the following two lines, keeping all options and other declarations.

```lean
  leftCoherence := a.pair (show (∅ : Open) < {false} by decide)
    (show ({false} : Open) < {false,true} by decide)
```

Run `direnv exec . lake env lean -EhasSorry -j1 FILE` on each file after
building the imports. The failing copy had SHA-256
`90d1b30a0ad92091e2aa862ab61eb9574b2dbff8736f768ec6c990c804b3c30c`.
The original passing file had SHA-256
`b9e9f2cb066595d3fdc17a4dd6d99a296cd273541c344a1108260e40edb5548a`.
It specializes the equation at an object, then unfolds the named triangle
projections and square definitions on both sides with `dsimp only`.
The resulting proof applies directly. This isolates one conversion cost
while retaining the old transformation's actual chain equation.

The same `Unreduced.lean` also passes on these pins when the heartbeat
allowance is doubled for this invocation.

```sh
direnv exec . lake env lean -EhasSorry -j1 -DmaxHeartbeats=400000 /path/to/Unreduced.lean
```

This exits 0 with the direct proof unchanged. The two runs establish failure
at 200,000 and success at 400,000. They do not establish the minimum passing
budget or compare execution time. The shorter proof below also passes at the default limit.

## Controlled comparison on 4.35

[#834](https://github.com/VladimirMarko/conaled/issues/834) covers the three
experiments below. The starting tree was
`21ee3ebeb8a550c30a12c27ea74a6f1469ef22cc`, with the pins above. The trials
used direct Lean with built imports from the verified tree, one worker per
process, a 180-second process bound and the default 200,000 heartbeats unless
specified. To check the [standalone experiments](../../experiments/dependent-elaboration)
from the repository root with current imports, run

```sh
direnv exec . lake build SquareKit.FiniteOverlap.TwoPoint SquareKit.FiniteOverlap.CompositionComponents
for f in experiments/dependent-elaboration/*.lean; do
  direnv exec . lake env timeout 180 lean -EhasSorry -j1 "$f" || exit 1
done
```

For the historical profiles build those imports at the starting commit and
pass the experiment or temporary file by absolute path. Add
`-Ddiagnostics=true -Dprofiler=true` for counters and phase timings. Processes
ran concurrently. The figures describe individual diagnostic runs, without
a controlled wall-time, CPU, memory or author-effort comparison. A timeout
censors the remaining work. The phase timings overlap and should not be added.
No frozen author trials were used.

### Triangle conversion (#848)

Keep the inferred intermediate proof. In the complete file, direct application
and eta expansion (`fun x => a.pair … x`) both timed out at `isDefEq` at the
left field. Direct application still passed at 400,000. Introducing `x`,
binding `have w := a.pair … x` and then using `exact w` passed at defaults
without either side's unfolding list. This worked first on the left alone and
then on both sides. The [production arrow](../../SquareKit/FiniteOverlap/TwoPoint.lean)
uses that form. A separately typed theorem on the same left chain also
passed in the full file. [Conversion.lean](../../experiments/dependent-elaboration/Conversion.lean)
checks that alternative with a shared arrow core. It needs a separate statement
of the chain equation and has no second caller here.

For a smaller comparison, keep only the arrow after importing the original
module. Use the initial commit's `TwoPoint.lean` and the experiment header
to construct the following files outside the checkout. `Direct.lean` here
is the full `Unreduced.lean` above.

```sh
{
  sed -n '1,11p;13,17p' experiments/dependent-elaboration/Conversion.lean
  sed -n '184,212p' /path/to/original/TwoPoint.lean
  printf 'end IndexedMap.TwoPoint.Probe\nend SquareKit.FiniteOverlap\n'
} > /tmp/Pass.lean
sed '30,34d' /tmp/Pass.lean > /tmp/PassHave.lean
{
  head -n 26 /tmp/Pass.lean
  sed -n '194,195p' /path/to/Direct.lean
  tail -n +36 /tmp/Pass.lean
} > /tmp/Min.lean
```

| Left proof, right unchanged | SHA-256 | `triangleDiagram` / `toOld` reduction unfoldings | Outcome |
|---|---|---:|---|
| Direct | `154f790e0171d3816f3fec1122b2e229b84792589684defdefdfddcbfceb7d0a` | 328865 / 264495 | `whnf` timeout, exit 1 |
| Named projections with `dsimp only` | `fe5091f1601342def6cada6eb9e69d587f63e0ba4d9585362abc53ad3b738447` | 390 / 703 | exit 0 |
| Inferred `have`, no `dsimp` | `2c8bdb04531b9f8f17d707aedbef67c6cb4c25c41fd9e803c6b8e4ee7f0afdbe` | 4708 / 5108 | exit 0 |

The failing command also reported 35,031 uses of the definitional equality
heuristic on `FullDiagram.top`, 9.55 s in elaboration and no completed arrow
kernel check. Both successes had kernel diagnostics. The profiler reported
1.93 / 1.82 s for tactic execution and 645 / 789 ms for type checking,
respectively. Explicit unfolding still has the lowest expansion counts.
Keep it as a fallback if the local binding becomes expensive. These counters
locate repeated conversion between presentations without identifying a
specific implementation defect.

### Target face of the composite pair (#848)

A recovered diagnostic copy of `GlobalPairResolvedTargetDiagnostic.lean`
(SHA-256 `bfee219f69f4720b0cbae4f48d706443163e987b43e263707d157b8efe4f7e6d`)
reproduced the round 9 trace through `targetFace unfolded` and the `whnf`
timeout at line 1271. The original log names a mutable trial file, so byte
identity with that run is unconfirmed.

[Pair.lean](../../experiments/dependent-elaboration/Pair.lean) ports the
obligation to the published definitions. Both alternatives use the same
`targetFace`, edge corrections and pasted component. The block comment
preserves the attempted proof. Extract the two inputs with

```sh
p=experiments/dependent-elaboration/Pair.lean
sed '/^\/-$/d; /^-\/$/d; /^  erw \[targetFace_component/d' "$p" > /tmp/Retry.lean
sed '/^\/-$/,/^-\/$/d' "$p" > /tmp/Recovered.lean
```

* `Retry.lean` (`9bac671c66fb6a5724c2f145b2a3127ee6b08c036db1ea8d594c647982416054`)
  exhausted 200,000 and 400,000 at `whnf` (exit 1). Splitting the five
  rewrites stopped at the first, before the trace after `erw [hsh]`.
  At defaults the profile attributed 8.33 s to the rewrite sequence and
  reported 58,703 unfoldings of `Pseudofunctor.comp` in the failing diagnostic
  block. Earlier kernel work does not certify the unfinished proof.
* `Recovered.lean` (`61291b57dc8e852069f197b3b8259ad39484619b71ff11779e2be58c655604ab`)
  passed at defaults (exit 0). It rewrites with `targetFace_component` and
  `clean_component`. The corresponding block reported 6,665 such unfoldings.
  [CompositionComponents](../../SquareKit/FiniteOverlap/CompositionComponents.lean)
  proves the first lemma by exposing the shift and two edge normalizations
  separately and recovers the full pair formula in `GlobalPairResolvedResult.component`.

To isolate the expensive step, replace the one proof line in `Recovered.lean`
with the following incomplete probe. The statement stays fixed.

```lean
  have hsh := shiftNorm_component H K hij hjk x
  simp only [targetFace, appIso_trans, appIso_whiskerLeft, appIso_whiskerRight]
  trace "before shift"
  erw [hsh]
  trace "after shift"
```

This produced `c51ea87cff45c5581c5e6e8a159d0b614bf291c5b60a22d437b102dda5b1424c`.
Only the first trace appeared. The profiled timeout was at `isDefEq` in
`erw`, with 7.73 s attributed to rewriting. The plain run timed out at
`whnf`. Keep the named faces. Before any upstream report, separate the
cost of matching after unfolding from the cost of checking a successful
rewrite in a smaller, independent example.

### Evaluating transport (#847)

The starting commit freezes both caller statements and proofs in
`GlobalTransportEvaluation`. The left unit evaluates `transportLeft` to the
actual left unitor. The five-part composite retains its rebased middle arrow,
both unitors and whiskering. In both cases the endpoint types vary, so
the conclusion is heterogeneous. Neither the mixed-unit laws in
[StrictChains](../../SquareKit/FiniteOverlap/StrictChains.lean) nor
`appIso_eqToIso` alone evaluates these composites.

[Transport.lean](../../experiments/dependent-elaboration/Transport.lean)
combines `heq_of_eq` and Mathlib's `Iso.ext` in a private lemma about the
forward component. Moving `apply evaluated` before the endpoint equalities
fails to unify both conclusions. Its two isomorphisms must already have
the same endpoints. After eliminating one equality for the unit and three
for the composite, the lemma succeeds. It replaces two applications with
one, leaving simplification for the unit and expansion plus `bicategory`
for the composite. It removes no equality witnesses from the statements.

The reserved right unit passed unchanged in shape with the same technique.
It is a mirror case, so we also checked `rebaseIso_app`. There, eliminating
the two endpoint equalities makes the goal reflexive. The same works for
`rebase_app`. No new casts or budget overrides were needed. The production
proofs keep the existing interfaces, drop two, three and two pseudofunctor
case splits respectively for left, composite and right, and replace six
splits per rebasing proof with two. These improvements also passed without
the helper. Keep the small helper experimental and defer a broader transport
API until it can discharge endpoint work for unrelated callers.

### Checked substitution (#849)

[Rewrite.lean](../../experiments/dependent-elaboration/Rewrite.lean) tests
a file-local `try_subst e`. It requires a local equality mentioned in the
goal, declines if ordinary `rw` works, and asks Lean to substitute using
that witness. Substitution updates dependent hypotheses along with the
goal. The tactic prints the residual state. The unit example still needs
extensionality, whiskering simplification and the unitor law. The reserved
`Fin.cast` example still uses the original hypothesis. Lean checks both
complete proofs. No proof obligation is discharged by the diagnostic itself.

An unguarded fallback could eliminate an unrelated equality or accept a
variable instead of a proof. Regression examples now reject both, an
ordinary rewrite and equality between two successors with no variable side.
The original `strict-chain-extension-r8.log` records an ill-typed generalized
unitor equation at line 65. The saved trial now contains the later repair.
Replacing `rw [e]` with `generalize u = v` in the small case reproduces
the ill-typed result on a new input.

Prefer explicit `subst` when the dependency is known. The prototype costs
one invocation like `subst`, repeats a rewrite attempt and cannot distinguish
all causes of rewrite failure. Retain it as an opt-in test of checked feedback.
Defer automatic suggestions and language changes. A future diagnostic should
identify the failed dependency and validate any suggested edit in context
before presenting it.

## Questions for library, tooling and language work

- **Library boundary:** can one typed transport/evaluation interface discharge
  repeated endpoint conversions across several consumers? Preserve actual
  selected components, all coherence and the original hypotheses. Compare
  preparation and maintenance costs with recurring caller work.
- **Tactic assistance:** can a dependent rewrite detect the stale equality
  witness and propose an appropriate elimination or transport lemma? The
  proposed repair must preserve dependencies and produce a checked proof.
  Blind replacement or deleting comparison data is not a solution.
- **Elaboration and reduction:** which expansions consume the budget, and does
  a stable opaque boundary or explicit return type improve the same complete
  client? Minimize and profile before attributing the failure to conversion,
  unification, simplification or the kernel.
- **Future language:** test whether an explicit transport operation, inferred
  typed comparison or clearer reduction boundary improves these same tasks.
  A Lean-compatible surface alone does not establish different elaboration
  behavior. Any changed conversion rule needs its own checking, semantic and
  metatheoretic account; this record selects none.

For each added case retain the intended statement, exact failing and passing
sources, pins, command, settings and diagnostic. Distinguish an unsupported
mathematical requirement from search exhaustion or a failed tactic. Record
only measured resource quantities, and preserve unsuccessful interventions.
Use a held-out consumer before recommending broad adoption; coordinate matched
author trials with [#117](https://github.com/VladimirMarko/conaled/issues/117).
The initial examples are known to the implementer and are not independent
productivity evidence.

## Where the shift stalls (#867)

**Keep the named components.** Matching alone exhausted the budget in
the expanded example. The first competing component is expensive even
when there is no shift to replace. Defer upstream reporting until a
small independent example retains that comparison.

At `aa83004f` on the same 4.35 and Mathlib pins, rerun the focused build
above before using direct Lean. Generate inputs only in a fresh directory.
[Probe.py](../../experiments/dependent-elaboration/Probe.py) keeps the
statement, local options and preceding proof fixed except for the indicated
changes. The following loop deliberately continues after failed probes.

```sh
e=experiments/dependent-elaboration
d=$(mktemp -d)
direnv exec . python3 "$e/Probe.py" "$d/inputs"
sha256sum "$d"/inputs/*.lean
for f in "$e"/*.lean "$d"/inputs/*.lean; do
  rc=0
  direnv exec . lake env timeout 180 lean -EhasSorry -j1 "$f" >"$d/$(basename "$f").log" 2>&1 || rc=$?
  echo "$rc $f"
done
direnv exec . lake env timeout 180 lean -EhasSorry -j1 -DmaxHeartbeats=400000 "$d/inputs/Retry.lean"
```

The three hashes for Retry, Recovered and Single match the #848 record.
Pair and Recovered passed. Retry timed out at both budgets and Single
printed only the first shift trace. The same outcomes held with the earlier
`21ee3ebe` CompositionComponents built over unchanged PairComposition
dependencies. For that historical comparison, use the original checkout's
built imports as described above and the absolute paths of the generated
files. The first exploratory direct run before the focused build could
not resolve `shift_triple`. Lake rebuilt the changed modules, and both
imported object files then matched the verified master workspace.

| Input | Difference from Single | Result at 200,000 |
|---|---|---|
| Ordinary | Use `rw` | No matching occurrence. The exposed shift uses `eqToIso`. |
| Occurrence | Select occurrence 1 with `erw` | Timeout. Finding that occurrence still requires comparison. |
| Early | Try `erw` before unfolding | Timeout. |
| Typed | Use the production `change` naming the three components, distribute evaluation and use `rw` | Both traces. The remaining component goals are intentional. |
| Match | Run only through the relevant stages of the rewrite algorithm | About 188,846 left at entry to `kabstract`. Timeout before it returns. |
| First | Independently compare just the first same-head, same-arity candidate with the shift | About 188,801 left before `isDefEq` on the pasted normalization. Timeout inside that comparison. |
| NamedDefault | Named components with default transparency in matching | Timeout during matching. |
| NamedReducible | Named components with reducible transparency in matching | About 185,700 left before matching, 184,723 after, 177,013 after checking the motive and 168,525 after separately checking the replacement target. Deliberate stop. |

Each generated shift probe exits 1 except Recovered and Reflexive. Check the
messages, since an exit code alone cannot identify a phase. Counts use
remaining internal heartbeats divided by 1,000 and include instrumentation.
The matching probe follows Lean's `Meta/Tactic/Rewrite.lean` for this
local equality. The separate result check is additional. These are
metaprogram checks, with no kernel acceptance of an incomplete proof.
The successful complete proofs in Pair and Recovered exercise the kernel.
The comparison isolates a sufficient cost, without assigning every cost
of the long tactic to one reduction or claiming an exact minimum budget.

Reduced removes the import of CompositionComponents, copies the shift
definition, takes its component equation as a hypothesis and asks only
for reflexivity of the pasted component. Attempting the irrelevant rewrite
still times out. Reflexive proves that very statement by `rfl`.
[Independent](../../experiments/dependent-elaboration/Independent.lean)
removes all project imports. It retains component evaluation and a
preceding component but abstracts the transformations. The rewrite now
succeeds. The missing reduction is a small pair of concrete transformation
expressions with the expensive definitional comparison. Nothing here
justifies changing the production proof or Lean defaults.

## Checking a substitution suggestion (#868)

**Prefer explicit substitution.** Lean already prints the invalid motive
and both types. In the unitor goal, abstracting `u` leaves `e : u = 𝟙 b`
where `eqToIso` expects a proof at the new variable. For `Fin.cast` the
same problem occurs with `m` in `e : m = n`. The stock suggestions concern
occurrence selection, simplification and conversion. They omit the
specific edit `subst e` and its effect on dependent hypotheses.

[Advice.lean](../../experiments/dependent-elaboration/Advice.lean) tests
that extra feedback locally. To see the stock errors separately, run

```sh
sed 's/^  fail_if_success rw \[e\]/  rw [e]/' "$e/Rewrite.lean" >"$d/Stock.lean"
direnv exec . lake env timeout 180 lean -EhasSorry -j1 "$d/Stock.lean"
direnv exec . lake env timeout 180 lean -EhasSorry -j1 "$e/Advice.lean"
```

The preview attempts the forward rewrite, renders its error and restores
the saved state. It requires a local variable on the left and a visible
equality named as the mismatched argument in the failed motive. It tries
the actual substitution, renders all remaining goals in their new
contexts and restores the caller even on failure. Only the message
survives. The unused-tactic linter is disabled at the observation sites
because a successful preview deliberately leaves the goal unchanged.
The examples replay the printed edit. The unitor case still needs
extensionality, simplification and equality of the unitors. The finite
index case eliminates `n`, reuses `h : i.val = k` unchanged and retains a
second goal. A separate vector cast tried after choosing the rule
succeeds by reflexivity after the edit.

All three suggestions replayed. None appeared on the five negative
examples, including a target containing `e` where the first bad argument
is instead `i`. The one-internal-heartbeat test catches a real timeout,
checks the goal list and assignment and continues with the original
witness. These are small regression cases. The rule misses dependencies
reported through another argument, hidden witnesses and changes of error
format. It also requires the caller to identify the equality.

The preview caps additional work at 10,000 user heartbeats or the
remaining budget, whichever is smaller. Checking is cooperative and the
outer process cap still applies. The replay loop above also generates
three passing versions of Advice. Each prints the remaining budget at
entry, after any diagnostic and after substitution. The stock control
tries the same rewrite, renders its failure and restores the caller.
The direct control simply substitutes. The table gives approximate
differences in user heartbeats in separate processes.

| Goal | stock_error | advise_subst | direct |
|---|---:|---:|---:|
| Unitor | 307 | 340 | 252 |
| Finite index | 264 | 279 | 250 |
| Vector | 267 | 275 | 250 |

The first two columns measure through the message. They exclude the
subsequent edit, which still costs about 250–253. These small samples
include instrumentation, with no claim of a speedup. The preview adds
an actionable edit but repeats work, and its heuristic depends on how
Lean prints the failure. Keep it as a standalone comparison. No general
editor hook or change to the calculus follows.

## Computing the entire stack program during proof checking

The [guarded choices experiment](language-programme/guarded-choices.md)
(#870) admits two proofs of the same pair of executable results. Both
pass on Lean 4.35.0. One reduces the substituted program, compiler and
stack interpreter on concrete data. The other rewrites with the general
execution theorem and the order calculation before reducing the pair.

After `lake build Examples.ChoiceSubstitution`, feed this to
`lake env lean --stdin -EhasSorry -j1 -Dprofiler=true -Dprofiler.threshold=0`.
Repeat in a fresh process with the rewrite deleted.

```lean
import Examples.ChoiceSubstitution
open SquareKit.GuardedChoices
example : run forward 2 = (7,6) ∧ run reverse 2 = (8,7) := by
  rw [run_eq, run_eq, (ordered 2).1, (ordered 2).2]
  exact ⟨rfl, rfl⟩
```

| Proof | Import | Elaboration | Tactic execution | Type checking |
|---|---:|---:|---:|---:|
| Direct | 917 ms | 6.52 ms | 987 ms | 241 ms |
| Rewrite | 920 ms | 1.39 ms | 3.24 ms | 0.56 ms |

Single samples from the summary counters, with both inputs importing the
same built client. These measure recurring caller work. The library still
needs `run_fields` for arbitrary sections and its specialization `run_eq`.
Keep execution as a separate observation. Converting a large closed
example by reflexivity repeats work even when a checked theorem already
predicts the result. No timeout or compiler performance claim follows.

## Replaying a file through an indexed certificate (#924)

Build `Examples.TheoryAdmission`. In the [signals example](language-programme/theory-files.md)
run `theory "$file" emit first blink > "$out/First.lean"` and check
with `lake env lean -EhasSorry -j1 -Dprofiler=true "$out/First.lean"`.
The generated theorem retains the source, comparison name and program
name as indices of [Certified](../../Examples/TheoryReplay.lean).
Its first field retains the obligations. Its other field gives the
guarantee by matching the result of parsing and resolving the request.

To isolate a conversion, keep the import, open, source and file equality
from First.lean. Replace the theorem with

```lean
def Expanded (src route program : String) : Prop :=
  match request src route program with
  | .error _ => False
  | .ok ⟨_, _, q⟩ => q.Guarantee

example : Expanded source "first" "blink" :=
  (certify source "first" "blink" (by decide +kernel)).guarantee
```

This example projects the existing field into a separately written
statement. It hits the default recursion limit on Lean 4.35.0.
Adding `set_option maxRecDepth 2000 in` immediately before this example
reached the default 200,000 heartbeat limit during weak head normalization.
The generated theorem passes at default settings. A sample attributed
8.97 seconds to type checking. Keeping the indexed result spares the
elaborator this conversion. It still costs the kernel work to check the
file. For clients that need the expanded guarantee, consume the field
generically before specializing to a large source.

An earlier attempt to construct a computable decision instance by
simplifying the goal introduced equality transport that stopped reduction.
The [finite table laws](../../Examples/FiniteTheory.lean) now use
`decidable_of_iff` for the nullary and binary cases and reuse the unary
decision directly. This is a separate issue from converting the result.

## Reusing checked token rows (#940)

Build `Examples.CheckedSource` and follow the [replay](language-programme/reuse.md#replay).
In a copy of [Reuse](../../experiments/theory-files/Reuse.lean) replace
`parsed rows_read resolved` in `file` with `by rfl`. Direct conversion
from `parse rowsFile` to the displayed book hits the default recursion
limit in Lean 4.35.0. Rewriting the concrete input after unfolding
the parser can pass but still spend seconds converting large terms.

Keep the same equality. First prove `rows rowsFile = rowsData` by
`decide +kernel`. Check `parseRows rowsData` against the book by
reflexivity. Combine the equalities using the generic
[`FileEvidence.parsed`](../../Examples/CheckedSource.lean), which
applies congruence to `parseRows` before specializing to the actual
source. The reader and the book agree at the default limits. The
first check still costs seconds but unrelated requests can reuse it.

## Expanding bindings before checking a guard (#925)

Build `Examples.SharedChoices` and run the [repeated mux](language-programme/sharing.md#replay)
with six bindings. In Lean 4.35.0 the original `emit` proof reaches the
default heartbeat limit at `isDefEq` in `change`. Its final inequality
contains 729 references to one input. Replacing the tactics after
`change` with `grind` leaves the timeout in place.

Keep the same tokens, domain and `Uniform` theorem. Use `shared` to
apply [`shared_iff`](../../Examples/SharedChoices.lean) instead. One
equation introduces each local, which can occur in many later guards.
This conversion and the subsequent proof succeed at the default limits.
This repair changes the intermediate proposition with a proved equivalence.
Splitting all the resulting conditionals can still create many goals.

## Checking longer source files (#943)

In the [proof script replay](language-programme/proof-scripts.md#replay),
the direct #940 check of both whole files with `decide +kernel` was
stopped above 12 GB resident memory. In a copy of `Original.lean`,
replace the proof by `verify rfl rfl (by decide +kernel)` to see the
separate recursion depth failure in Lean 4.35.0. Checking the derivation
on the literal rows alone succeeds.

Keep the full input and the same statement. [`rows_join` and
`from_lines`](../../Examples/ScriptReplay.lean) split the proof at
newlines. Check that the lines reconstruct the file and that their
concatenated token rows agree with the supplied rows. Both checks
succeed at the default limits. Text reconstruction still takes most
of the replay time. Track continued scaling work under #834.

## Comparing order instances in the isolated arithmetic environment (#936)

Use the [pinned replay](language-programme/subsystem.md#replay) with
Lean 4.36.0. In the until case of
[`Original.sat`](../../experiments/monitor-rca/RichBridge.lean), the
model and the host both print the endpoint condition as `d ≤ n`.
They use different instances of `LE ℕ`. Passing the witness unchanged
fails. An `omega` proof using the unconverted hypothesis also failed
kernel checking in a private reproduction.

Prove the model comparison equivalent to `d < n + 1` in arbitrary
models first. Transport along `arithmetic_le` and apply
`Nat.lt_succ_iff` explicitly to cross the boundary. The strict waiting
condition on earlier offsets already uses compatible relations.
The earlier `Bridge.arithmetic_max` handles the related maximum issue.
Neither fix changes the bound or relies on instance priority.

## Reusing the full input witness (#945)

For the 791-byte script in the [replay benchmark](language-programme/prepared.md#replay),
changing the text witness to a literal list of characters did not fix
the cold check. On the first 12 lines, asking `rfl` to identify the
source literal with `String.ofList` of those characters hit the default
recursion depth. On all 60 lines, `decide +kernel` on string equality
or equality of the byte lists took about 6.7 seconds just for the
source equation. A separate comparison using `toList` on whole inputs
was stopped at about 9 GB resident memory. Preserve the line witness
and the source-indexed statement. Import the row theorem for repeated
requests. To demand identical text, require explicit equality between
the fresh `include_str` and the prepared input before transporting rows.
Unifying row types alone can accept an extra space on short examples.
Keep the original single request path.

## One large source equation in a shared proof (#957)

A private version of the [shared interpretation example](language-programme/shared.md#replay)
used one 1,575-byte file. The declaration applying `verify` to
`Script.from_lines` and the acceptance decision for the forward path
timed out at `synthesize pending MVars` (200,000 heartbeats, about
45 seconds). A separate attempt to check that two concatenated pieces
equalled the original string with `decide +kernel` was stopped around
13 GiB resident memory. This does not isolate a single cause of the
first timeout.

Make the sections separate author inputs. The
[emitter](../../scripts/Shared.lean) checks one line witness per
`include_str`, then uses the list laws to prove the rows of the entire
ordered input list. Check each request against those rows. This keeps
the exact contents and order of the new files and permits two requests
to share one tokenization proof. It changes the input interface. There
is no proof about concatenation into the old single file or general
bound on a safe section size.

## Turning a witness into a forced pair (#961)

In the [turn example](../../experiments/interpretations/Forced.lean),
checking the equality of the folded operation tree with (3,1) worked.
Specializing `forced_by` directly to prove membership in the computed
closure reached the default maximum recursion depth. Even binding
the specialized `FiniteGeneration.mem_iff` with `have` first left a
recursion failure in the final application.

Prove the implication from a replayed tree to membership in **any**
compatible extension while the destinations and input set are still
variables. Then specialize [`unavoidable`](../../Examples/ForcedPairs.lean)
to the same concrete tree. For the concrete membership question,
rewrite the computed set by `inferred` before checking membership.
This preserves both the universal explanation and the concrete pair.
The example does not isolate the kernel reduction responsible.

The [reverse direction](../../experiments/interpretations/ExtractTurn.lean)
also exposed this friction in #980. Supplying `forced_difference` to a
specialized extractor indexed by membership reached the default
recursion limit, including through a wrapper with a `forced` premise.
Keep the proof of completeness generic (`recover_iff`). For the concrete
observation, map the program display over the optional answer and
check equality with the expected success using `decide +kernel`.
This also tests the executable decision on the original inputs.

## Reflexivity for a large included string (#950)

For the [prepared file](language-programme/characters.md#replay),
ordinary elaboration of `Eq.refl input` at
`input = String.ofList characters` reached the recursion limit.
The [literal_text tactic](../../Examples/CharacterSource.lean) asks
kernel conversion directly for the diagnostic and assigns the same
reflexivity term. A private control omitting the diagnostic and
changing the text failed declaration checking with a kernel type
mismatch. Keep the independent `include_str` on both preparation and
use. Rewrite with `String.toList_ofList` before deciding the rows.
This worked for the #945 edits and for both #957 requests in one
file with a separate preparation theorem. The extra character list
increases object size.

The same tactic reached **kernel** recursion depth on the 9,039-byte
[inline program](language-programme/auxiliary/README.md#replay) under
Lean 4.35.0, even with a flattened list of short character blocks.
Separate the literal comparisons. Split the ASCII input into three files
of at most 4,600 bytes, verify the concatenation with `cmp`, and use
`include_str` and `literal_text` on each. Then rewrite `String.toList_append`
and `String.toList_ofList` before scanning the entire character stream.
The [proof](../../experiments/expressions/auxiliary/Run.lean) covers
the concatenated text. The association with the unsplit file now uses
the external comparison. The byte boundary is specific to these fixtures.

## Substituting through a proposition alias (#971)

On Lean 4.35 even `subst e` can fail without a stale witness.
For `abbrev Truth := Prop`, a predicate `P : Nat → Truth` and
`e : n = m`, substitution in the goal `P m` reports an invalid
motive for `Eq.ndrec`. The [minimal control](../../experiments/dependent-elaboration/Predicate.lean)
has no project imports. Remove `fail_if_success` to see the error.
The same substitution with codomain `Prop` succeeds.

With `a : P n`, use `Eq.mp (congrArg P e) a` or give the predicate
an explicit `Prop` result via a local abbreviation and change the goal
to use that abbreviation. In the [author comparison](../../experiments/expressions/histories/Bridge.lean),
`Erased` and `Generated` expose `Prop` without changing the authored
claims. This also allowed Boolean case analysis in `erases_iff`.
Retest the negative control on toolchain changes.

## Function composition under a wrapper (#989)

The [style comparison](../../experiments/expressions/documents/style/LinkStyle.lean)
uses an equality between functions obtained from a polymorphic program
and from its recovered syntax. The sequence case applies binary
congruence to two induction hypotheses. Here is a smaller check
on Lean 4.35.0. It needs neither a dependent index nor the compiler.

```lean
import Applications.Stack.Machine

def chain {A : Type} (p q : A → A) := fun x => q (p x)
def wrapped {A : Type} (p q : A → A) := chain p q

example {A : Type} {p q f g : A → A} (u : p = f) (v : q = g) : wrapped p q = g ∘ f := by
  fail_if_success exact congrArg₂ (fun x y : A → A => y ∘ x) u v
  have joined := congrArg₂ (fun x y : A → A => y ∘ x) u v
  exact joined

example {A : Type} {p q f g : A → A} (u : p = f) (v : q = g) : chain p q = g ∘ f := by
  exact congrArg₂ (fun x y : A → A => y ∘ x) u v
```

Save as a Lean file and run `lake env lean -EhasSorry -j1` on it
after building the import. Removing `fail_if_success` exposes an
application type mismatch on `u`. Lean expects `(fun x => x) = f`
where the proof gives `p = f`. Without the wrapper the same direct
application succeeds. Keeping the wrapped statement and inferring the
proof before supplying it to the goal also succeeds, as in the style
comparison. This is a type mismatch at the application, distinct from
the [triangle timeout](#triangle-conversion-848). No resource changes
were needed. The example isolates a difference in elaboration. It
does not establish a cause inside the unifier.

In the preceding [splice trial](language-programme/splice.md),
the direct author independently used the same repair for a different
projection problem. Inside a pair equality,
`congrArg Prod.fst (ih p)` expected the induction hypothesis to
establish the equation for the whole splice. The second projection
had the same problem. Binding each projection before applying
`Prod.ext` worked. The [first attempt](../../experiments/expressions/documents/splice/lean/first.patch)
reconstructs the failure from the checked version. Both examples use
the same proof construction before and after the change.

## Supplying the token list to shared replay (#981)

The [repair example](language-programme/repair.md#replay) checks a
1,882-byte file. Run `lake env python3 scripts/benchmark-text.py --case one`
after the [benchmark build](language-programme/input-cost.md#commands)
to compare the proofs. The line witness reached kernel recursion depth.
Both character routes checked the same input.

The earlier two-generator replay had a second problem. To reproduce
it in the project shell, extract the previous driver from the repository
root and run it with the same imports built.

```bash
driver=$(mktemp)
git show ac7076901c9280b63599c117ac3aa147e392a7d8:experiments/interpretations/repair/replay.sh > "$driver"
bash "$driver"
```

In the printed evidence directory, copy `Checked.lean` to
`Implicit.lean` and replace both occurrences of
`@verify inputs tokens selected answer readInputs` with
`verify readInputs`, keeping the final `(by decide +kernel)`.
From the repository root run `lake env lean -EhasSorry -j1` on the
copy. The shorter application reached maximum recursion depth twice.
Giving the four implicit arguments explicitly checked both original
`Evidence inputs selected answer` theorems with unchanged limits.

In the current single-generator replay the analogous change from
`@Shared.verify inputs tokens selected answer readInputs` to
`Shared.verify readInputs` checked successfully. The two drivers
construct their input evidence differently. This comparison does
not isolate the cause of the earlier failure.

## Inferred endpoints change a selected expression (#1028)

Run `bash experiments/expressions/reuse/replay.sh` with the pinned
toolchain. In the printed directory compare `unpinned/arguments.log`
with `generators-change.forms` at the theorem `change`. When the outer
endpoints of the chain proving preservation are left to Lean, it
uses the composite `afterMap (Trees X) A B v w` applied to a fork
and to each child. The explicit proof writes `v (w ...)` at each
place. Both proofs check. The inferred one fails the separate
structural comparison with `reference mismatch at change`.

Writing those two endpoints explicitly in
[`shortGenerators`](../../experiments/expressions/reuse/changed.forms)
keeps the other eight arguments inferred and restores the selected
application tree. See the [comparison](language-programme/reuse/README.md)
for the limits of that check. Require this distinction when preserving
specific source choices. Ordinary type checking accepts either expression.

## Inspecting a failure under its dependent context (#1127)

In [the unary counterexample](../../Examples/UnaryCounterexample.lean)
a failed decision produces a package carrying a context type, two
assignments and a term over that type. Binding the result of
`exhibit u h` to `f` inside the false branch and inspecting
`compile f.term` alongside both evaluations in a tuple reached
200,000 heartbeats at `whnf`. Naming the two models locally was
insufficient. The working `observeFailure` takes the two models
and a failure at those models as parameters. Its projections can
be checked with a variable for the package, before the application
supplies the search result. The default budgets suffice. This
isolates a useful boundary without attributing the timeout to a
particular reduction in the search.

## Checking projected entry points (#1108)

The theorem `SingleDraw.Ordinary.installed` compares four installed
executors with the ordinary compiler on every request. Giving all four
proofs directly hit the recursion limit in Lean 4.35.0. Changing the
goal first to the four applications of `user_run` hit the same limit.
Reducing just the entry constructors and their four named executors
with `simp only` before supplying the proofs worked at default limits.
The statement still refers to the installed executors.

To reproduce after running [the draw trial](language-programme/projects/draw.md),
set `out` to the printed evidence directory. From the repository root,
run the following in the project shell.

```sh
sed '/^    simp only \[entry_shared/,+1d' "$out/translation/Relate.lean" >"$out/Before.lean"
lake env bash -c 'export LEAN_PATH="$1/translation:$1/base:$LEAN_PATH"
  lean -j1 -EhasSorry "$1/Before.lean"' _ "$out"
```

The comparison changes the route Lean takes to check the application.
It does not isolate which unfolding consumes the budget.

## Comparing a list at an authored state type (#1164)

In [the stream project](language-programme/projects/codata.md) the emitter
makes State a `def`. This matters even for pairs of naturals. On Lean
4.35.0 the following test needs only Init. The last equality checks.
The first two clients fail to find `BEq (List State)` and `Repr (List State)`.

```lean
def State := Nat × Nat
def compareState (a b : List State) := a == b
def displayState (a : List State) := reprStr a
example (x : State) : x = (x.1, x.2) := rfl
```

Merely ascribing `(a : List (Nat × Nat))` to the argument of `reprStr`
still failed, as did ascribing both arguments of `==`. Giving a new local
a declared type worked.

```lean
def compareLocal (a b : List State) :=
  let xs : List (Nat × Nat) := a
  xs == b

def displayLocal (a : List State) :=
  let xs : List (Nat × Nat) := a
  reprStr xs
```

A private #1155 runtime probe used this repair on the installed output
of the changed project. A separate equality rewrite across the generated
state type in #1153 worked by composing two specialized prefix equations.
This differs from [substituting a proposition alias](#substituting-through-a-proposition-alias-971).
Replacing `def State` with `abbrev State` also passed the small instance
test. [#1164](https://github.com/VladimirMarko/conaled/issues/1164)
compares the recurring caller cost with explicit choices of interface.

### A transparent alias can select a different observer (#1164)

The [emitted consumer comparison](language-programme/projects/aliases.md)
reproduces both failures above. Replacing only the generated state
definition by an abbreviation in an isolated copy recovers both instances.
It also makes a higher priority local state instance apply to plain pairs.
The same function on (2,3) now selects 3 instead of 2. Specialize the
operation at the representation before entering the local scope if the
choice matters. The dependent coordinate proof uses `List.get_of_eq`
with the installed prefix equality and works in both cases.

## A bounded list check enumerated every function (#1139)

The [unary checker](language-programme/projects/frontier.md) has a
finite carrier X which is itself a pair of function spaces. With a
`Fintype X` instance in scope, the old expression
`decide (∀ x ∈ rows, P x)` selected
`Fintype.decidableForallFintype` on X followed by a membership test.
Under `set_option pp.explicit true in`, print the definition and look for
the outer quantifier and its enumeration. In this case it includes
`Pi.instFintype`. This is different from `Fintype.decidablePiFintype`,
which tests two functions for equality over their inputs.

Use `rows.all fun x => decide (P x)` for the intended bounded traversal.
`List.all_eq_true` and `decide_eq_true_eq` recover the specification.
The same logical certificate now runs on 64 rows in a space with
4 × 64^64 elements. Inspect the implicit arguments even when the
small example and the proof both pass.

## Specializing a rule over two dependent products (#803)

The [extension rule](../../SquareKit/Internal/Cubical/SmoothExtensionRule.lean)
first abstracts over branches and then over motives. Initially
`SectionSpace.Universal i p q` was an abbreviation for the inner
`ExtensionRule` at the generic motive. Applying it to a branch means
forming an `Application` at two pullback squares which themselves
depend on the supplied motive parameter. A first attempt to retain
both applications in a structure for the nested Code matches timed
out at `whnf` at 200,000 heartbeats. Recording their existence
propositionally passed but specialization remained expensive.

Keep the inner rule as a single field `extension` of `Universal`.
Project it in the [definition and construction of a run](../../SquareKit/Internal/Cubical/SmoothMotiveApplication.lean).
The [change of base](../../SquareKit/Internal/Cubical/SmoothFlatElimination.lean)
and [two matches](../../SquareKit/Internal/Cubical/SmoothEliminateCode.lean)
still take one rule and use it at different parameter squares.

In successive focused builds of `Examples.SmoothOpenCode` on dalco
with Lean 4.35.0, Lake reported 74 s and 77 s for those last two
modules with the abbreviation, then 2.2 s each with the structure.
The builds used the default proof limits. In a separate profiling
run of the first slow module, Lean reported 72.1 s for type checking
and 9.05 s for elaboration. These are local observations. The
experiment does not isolate a particular kernel reduction.

## Reading a dependent assignment (#803)

In a Lean 4.35.0 trial an assignment returned a function sending
each variable i to a subtype. Its value was a map w to the chosen
Code display. Its proof showed that w followed by the projection
was the pair of evaluated endpoints at i. Evaluating a term also
returned this subtype. For a variable, the substitution equation
compared the first projection after lookup with the first projection
of evaluation of the assigned term. The two expressions reduced to
the same map.

Checking the substitution theorem with a reflexivity proof for that
case reached a deterministic kernel timeout. Isolating the projection
equation as a separate reflexivity lemma reached the same timeout
there. Both trials used the default limits with the open Code client
imported. This does not isolate the expensive reduction.

[CodeValuation](../../SquareKit/Internal/Cubical/SmoothCodeValuation.lean)
uses a function to maps and a separate predicate on that function.
The substitution equation now passes with reflexivity at a variable.
The separate typing proofs remain essential. Check both
`Assignment.valid` and `eval_subst` when adapting the repair.
