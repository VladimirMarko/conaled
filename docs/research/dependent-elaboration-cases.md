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

These are retained development observations, not portable benchmarks yet.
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

To reproduce, copy that file as `Unreduced.lean`. In `def arrow`, replace
the whole `leftCoherence` field up to the start of `rightCoherence` with
the following two lines, keeping all options and other declarations.

```lean
  leftCoherence := a.pair (show (∅ : Open) < {false} by decide)
    (show ({false} : Open) < {false,true} by decide)
```

Run `direnv exec . lake env lean -EhasSorry -j1 FILE` on each file after
building the imports. The failing copy had SHA-256
`90d1b30a0ad92091e2aa862ab61eb9574b2dbff8736f768ec6c990c804b3c30c`.
The checked file had SHA-256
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
budget or compare execution time. The checked-in proof still passes at the
default limit.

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
