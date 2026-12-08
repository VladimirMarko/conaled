# Ordinary executable observations

The accepted #793 frontend is opt-in for the supported pure-total fragment
below. The [caller guide](../realization-callers.md#ordinary-observation-declarations)
connects it to #794's approved interface choices and [#795's targeted cost
findings](../../experiments/realization-costs/Decision.md). The #795 tracker
records publication acceptance.

Issue #793 adds a bounded, opt-in declaration frontend:

```lean
import SquareKit.ObservationFrontend

noncomputable def chosen : Nat :=
  Classical.choice (show Nonempty Nat from ⟨7⟩)

observation first : Nat := (3, chosen).1

example : first = 3 := rfl
example : first = first.source := first.correct
#eval first
```

The body is written once. The author supplies no erased wrapper, staging macro,
second executable definition or extraction proof. `first.source` retains the
mathematical expression. `first` is compiled from its normalized observation.
The kernel checks `first.correct`, including any supplied interface equations.
The existing ordinary `def first := (3, chosen).1` still fails on Lean 4.35.0;
the prototype is a new declaration boundary, not a change to Lean's `def`.

## Frozen fragment and setting

The public interface and author protocol are in
[`trial.md`](../../experiments/observation-frontend/trial.md).
The implementation is
[`SquareKit.ObservationFrontend`](../../SquareKit/ObservationFrontend.lean).
The checked clients import a separate
[`Providers`](../../Examples/ObservationFrontend/Providers.lean) module.

The supported setting is pure total Lean mathematics with executable Lean
runtime primitives. Ordinary products and records, nested projections, lets,
nonrecursive transparent named combinators, function composition, returned
lambdas and captured values are normalized. Dependent record projections can
discard an index occurring only in types. Existing total recursive algorithms
remain named primitive computations; the frontend does not unfold recursive
definitions indefinitely or synthesize new algorithms.

An observation selects a complete result, possibly a function or dependent
value. Its generated equality has the original type. Function equality covers
all inputs; it is not a list of tested applications. Mathematical square
packages and their original commutation proofs remain available. Runtime
projection does not imply that the other fields can be recovered from the
projected value.

The normalizer uses Lean's proof-producing simplifier and definitional
beta/let/projection/delta reductions. Syntactically present noncomputable
constants trigger unfolding of transparent, nonrecursive definitions.
Registered `observation_rule` equations are tried before unfolding.
They use the simplifier's matching rules, not an arbitrary semantic-equivalence
solver. The generated definition and equality are checked independently by
Lean's kernel. This is translation validation of each accepted declaration,
not a kernel-verified implementation of the metaprogram or a completeness
theorem for arbitrary Lean programs.

The simplifier has a finite step budget. Lean's normal elaboration budgets also
apply. Missing evidence, unsupported source dependencies and resource exhaustion
are not theorems of mathematical noncomputability. The halting control separately
reuses #792's genuine ordinary-computability obstruction.

### Why this lowering mechanism

| Mechanism | Contract and author consequence |
|---|---|
| Normalization | Pure total projection/composition equations remove unused fields before Lean's compiler sees them. This supplies the ordinary cases tested here. |
| Demand/relevance analysis | #792 proves query-occurrence inference after normalization for its scalar/product syntax. The frontend uses a conservative syntactic trigger, while the checked `oracle_first_code` theorem connects its ordinary source to that existing target contract. No weakest semantic dependency inference is claimed. |
| Typed erasure | Lean erases proofs and type-only data; the dependent payload test relies on that distinction. Existing `Realization` packages remain useful opaque-provider interfaces. Erasure cannot recover absent semantic values for a stronger observer. |
| Checked staging/replacement | A provider's proved observation equation can select an implementation before compilation. It preserves the entire requested result. The frontend performs the routine staging, rather than making each author write staging macros. |

These mechanisms serve different obligations. Normalization is the selected
frontend route for transparent pure-total composition; exact provider equations
handle abstraction boundaries and supplied algorithms. The existing compiler
and realization APIs retain their original roles and hypotheses.

### Effects and opacity

Dropping an unused mathematical field is justified by the pure-total source
equation. It does not preserve strict evaluation of divergence, exceptions or
observable IO. The frontend rejects discovered IO dependencies and declared
partial-recursion dependencies, including both a discarded and a demanded call
to `spin`. Dependency admission follows available definition and opaque bodies,
so an ordinary opaque wrapper cannot hide the same partial call. This inspection
reads dependency names; it does not make the body reducible or feed it to the
observation normalizer.
These declaration checks do not verify foreign implementations or the host
runtime. #792's `strict_pair_not_total` remains the formal separating case.

When a declaration's original kind is a definition or opaque constant but its
dependency body is unavailable, admission reports the unresolved pure-total
obligation. It does not infer totality from an exported signature or from a
logical observation equation. A total opaque producer with available dependency
metadata remains usable without exposing its body to normalization.

The opaque `unavailable : Nat × Nat` has no executable first-observation
contract and is rejected. The irreducible `sealed` producer exports a proved
first-projection equation; callers use it without opening its body. The
normalizer respects that opacity boundary. The provider, not each caller,
proves the equation. The generic `recovered_impl` equation also consumes the
existing `Realization.correct` contract: a full recovered mathematical square's
implementation can execute through its supplied selected value.

The attribute stores checked equations. It is not `implemented_by`, an
unchecked executor replacement or an oracle for arbitrary noncomputable data.
The existing proof audit still governs every proof dependency.

## Checked clients and statement review

[`Examples.ObservationFrontend`](../../Examples/ObservationFrontend.lean)
retains the following cases.

| Case | Full contract and discriminating observation |
|---|---|
| Direct, nested and named projection | The first result is independent of the unused chosen component. Ordinary named producers/combinators are imported across a module boundary. |
| Lets and composition | `localBinding` selects the used field after a let; `composed` applies the imported named projection twice. No duplicate runtime source is maintained. |
| Returned closure | `captured` retains the used natural and returns a function. A corresponding closure demanding the halting component is rejected. |
| Dependent record | `dependentValue` returns the payload numeral while its bound mentions the noncomputable index. Demanding #792's dependent index is rejected. No index needed by a decoder or branch is silently recovered. |
| Certified squares | `horizontal` and `vertical` use the original `Squares.compose`/`Squares.vertical`. Vertical middle-edge agreement remains an extensional mathematical obligation. `realizedComposition` consumes existing erased-model realizations through their public correctness law. |
| Same construction, changed observer | `oracleFirst` executes `(n+1, haltingAnswer n).1`; requesting `.2` fails. `oracle_first_code` connects the result to #792's `Nat.Partrec.Code` semantics; `oracle_second_no_ordinary` rules out all ordinary programs for the second observation. |
| Primitive repair | The supplied `primitive_chosen` equation realizes the chosen increment-by-two function on every input. The repair changes the available evidence, not the source program into a second manually maintained implementation. |
| Sorting/head #791 | `sortThenHead` uses the composed mathematical square. Its reusable supplied equation invokes the proved direct selector. Equality includes the whole optional record and first-on-ties identity. `retainedSort` executes the existing insertion realization when the full sorted list is requested; asking for the choice-defined full specification without a matching equation is rejected. |
| Relational #790 | `relational` projects the existing interval compiler's implementation from its full choice-bearing model. Its relation stays nonfunctional. `no_relational_witness_recovery` retains the impossibility of reconstructing every selected semantic witness from an interval. |
| Recursive carriers #796 | `recursiveCaptured` uses the existing primitive bridge and compiler. Exact decoded semantics and application-only admission remain distinct. The existing higher-order semantic-inspection counterexample and runtime-only inspector obstruction are retained. `richInspection` executes when the input actually supplies the richer semantic function. |
| Observation extension #267/#792 | The FIFO contents observer identifies two layouts, while the stronger layout observer distinguishes them. `no_old_quotient_recovery` rules out recovery from the old quotient. Supplying the richer FIFO state executes both observations. Rotation reuses the compatible-extension theorem and #792's selected-realization bridge. |

The generated `correct` declarations assert exact equality to their source
terms, with no new premise that assumes correctness of the composite.
Primitive/provider equations have their existing independent proofs.
`sortThenHead`'s `FirstMaximum` specialization consumes the direct selector's
full-record theorem, including its tie rule. The relational and information-loss
controls retain their universal quantifiers rather than choosing a favorable
semantic witness. The examples do not assert that their chosen but
extensionally computable presentations are mathematically noncomputable.

Erasing unused sort specifications does not turn sorting followed by head into
selection. That algorithm change comes from #791's supplied, proved equality.
The frontend adds no modeled work bound or runtime speed claim.

`RealizationBoundary.lean` additionally rejects the exact transported #796
semantic-inspection primitive through `observation`. Its weaker, decoder-correct
primitive is still provably unequal to the requested runtime result. A logical
carrier equivalence therefore supplies neither missing runtime evidence nor
permission to weaken the selected observation.

## Reproduction

```sh
direnv exec . lake build Examples.ObservationFrontend
direnv exec . python3 experiments/observation-frontend/check.py NEW_LEAN_ARTIFACT_DIR
direnv exec . python3 experiments/observation-frontend/agda/check.py NEW_AGDA_ARTIFACT_DIR
direnv exec . lake env lean -EhasSorry experiments/observation-frontend/RealizationBoundary.lean
direnv exec . python3 experiments/observation-frontend/independent-caller/check.py NEW_CALLER_ARTIFACT_DIR
```

For bounded native recompilation after a local correction, add
`--reuse-native COMPLETED_LEAN_ARTIFACT_DIR` to the Lean harness command.
Reuse requires matching pinned compiler/configuration inputs and generated C
hashes. The harness first relinks the retained objects to the prior recorded
executable hash and recompiles an unchanged control to the same object hash.
It then recompiles changed C inputs, relinks and executes the current program.
The object receipt distinguishes reused and recompiled inputs. This establishes
native artifact correspondence without claiming unchanged frontend source.

The Lean harness runs the unchanged repository source-policy checker on the
three frontend/provider/client modules, checks exact rejection diagnostics,
audits all safe declarations owned by those modules, runs runtime inputs 7 and 0,
emits C, compiles copies of the dependency C closure and links a native executable. It retains
commands, exit codes, separate process timings and source/artifact hashes.
Dependency caches are read-only inputs. The generated-code inspection separates
the direct selector from the retained sorting implementation.

The STA-001 correction passed source policy, audited 139 safe declarations, passed
fourteen exact local negative guards and the transported #796 missing-realization
fixture, and produced matching interpreter/native output for runtime inputs 7 and 0.
Imported demanded/discarded opaque wrappers also reject the partial dependency,
while the imported total opaque control executes. A separate metadata probe runs
the actual command elaborator against Lean's exported/import-all environments:
both demanded and discarded uses of a signature-only opaque declaration report
the unavailable-body obligation; the same total producer executes when its body
metadata is available. This probe does not claim support for importing the legacy
frontend from a new-style `module` file.
Of 2,327 C modules, it reused 2,326 verified objects and recompiled the changed
frontend object, plus the unchanged control used to validate the retained cache.
The frontend source and generated C differ from the frozen version. The newly
linked executable has the same SHA-256 as the prior executable; this is an
observed artifact result, not a source-byte-identity claim.
Generated `sortThenHead` calls `Head_select`; `retainedSort` calls
`Head_insertion`. `richInspection` reads the semantic function from its richer
input, while `realizedComposition` applies the retained runtime value twice.
Neither process timing nor module count is a modeled algorithmic cost or a
performance comparison.

The Agda harness obtains Agda 2.8.0, standard-library 2.3 and GHC 9.10.3 from
the repository's Nixpkgs pin
`26f4107e47e3ad0ffd0db220469ba83b6f6d96e8`.
It downloads Felix
`6f36d28097db7ea5f5df3263db3e8be08f74e490` and imports its actual unmodified
comma type, horizontal composition and vertical composition modules.
`Comma.agda` and `Erased.agda` are checked with `--safe`.
`Control.agda` is a deliberately assumed control and is rejected under `--safe`.

The ordinary Felix record retains `f₁`, `f₂` and `↻`. The explicit `@0`
alternative preserves the same identity-decoder square mathematics, with
checked erased recovery round trips; its erased second projection cannot be
requested as runtime data. No dot-irrelevant replacement is used.
Default GHC, strict-data GHC, strict GHC and JavaScript are separate cells.
Generated Haskell/JavaScript and process outcomes distinguish retained lazy
fields, strict forcing, explicit erasure and projection optimization.
An unavailable or unexecuted cell is recorded as unverified. A generated program
that runs and fails is an executed negative result, with its diagnostic retained.

### Executed backend results

All 44 cells were executed with Agda 2.8.0, GHC 9.10.3 and Node 24.21.0.
Every result takes runtime input 7; no failing composition initializer can
prevent unrelated projections from loading.

| Observation | Default GHC | Strict-data GHC | Strict GHC | JavaScript |
|---|---|---|---|---|
| Constructive first / second | 8 / 8 | 8 / 8 | 8 / 8 | 8 / 8 |
| Horizontal / vertical | 9 / 8 | 9 / 8 | 9 / 8 | Executed law-code failures |
| Safe explicit `@0` | 8 | 8 | 8 | 8 |
| Missing second, observe first | 8 | Postulate failure | Postulate failure | 8 |
| Demand missing second | Postulate failure | Postulate failure | Postulate failure | Undefined-function failure |
| Exposed construction/projection | 8 | 8 | 8 | 8 |
| Named producer/projection | 8 | Postulate failure | Postulate failure | 8 |
| Missing second under explicit `@0` | 8 | 8 | 8 | 8 |
| Supplied foreign second | 8 | 8 | 8 | 8 |

There are 34 successful executions, eight intended missing-primitive/strict-field
failures, and two generated-JavaScript composition failures. The latter report
`TypeError: exports.Category.∘≈(...) is not a function` in generated
`jAgda.Felix.Laws.js`: horizontal at line 37:133, vertical at line 34:133.
The traces pass through the actual Felix comma horizontal/vertical constructors.
They are tested failures in this pinned configuration, not unavailable cells or
evidence of mathematical noncomputability. No Felix or Agda internals were patched.

Generated Haskell retains three fields in the ordinary comma record;
strict-data/strict modes make those fields strict. The explicit-erasure record
becomes a newtype with one function field. The exposed projection becomes
increment arithmetic, whereas the named producer retains the absent field.
JavaScript retains `undefined` for the unimplemented postulate and `null`
placeholders for explicitly erased fields. Merely storing `undefined` does not
throw; applying the demanded second function does. Thus a successful first
projection alone establishes neither erasure nor cross-backend portability.

The foreign implementation returns the same observed value, but its
correspondence law is assumed and its COMPILE pragmas are rejected under
`--safe`. It is a separate trust control, not evidence for the safe library.
The safe explicit-erasure recovery round trips remain checked independently.

The harness exits 1 for the two constructive composition failures while retaining
every cell. To replay existing generated artifacts without rebuilding them:

```sh
direnv exec . python3 experiments/observation-frontend/agda/check.py --replay EXISTING_AGDA_ARTIFACT_DIR NEW_REPLAY_DIR
```

Adopt the bounded checked-normalization prototype for further trials; refine
opacity/primitive interfaces where reusable evidence is needed. Reject any
inference from this matrix to universal backend portability or a language
migration. Actual successes and failures, provider setup, recurring author
work, compile/runtime measurements and formal algorithm costs are distinct.

## Author evidence and adoption

The interface was frozen at snapshot
`6c4915ba60ab3de2b8ee1fdf9ad2bcbed8c0237c` before root's independent author trial.
The public syntax and generated declaration contracts remain unchanged, but the
implementation is no longer byte-identical. Integrated preflight rejected the
explicit definition-safety constructor token in the partial-program check.
The corrected frontend uses Lean's existing `ConstantInfo.isPartial` predicate
on the same companion declaration, retaining the outer opaque-definition check.
That API returns the same safety comparison for definitions and false for other
constant kinds. The source-policy checker itself is unchanged. Both demanded and
discarded partial-program rejection remain required.

Standards review then found that ordinary opaque wrappers hid these dependencies
from the definition-only traversal (STA-001). The admission check now follows
available opaque dependency bodies too, and rejects unavailable dependency
metadata explicitly. The normalizer and generated equality contract are
unchanged. The regression matrix retains local/imported demanded and discarded
wrappers, a nested wrapper, total opaque controls, and a noncomputable opaque
pair whose first projection still needs executable interface evidence.

The replay records both frontend hashes and the actual byte-identity result;
the correction is disclosed rather than treated as the frozen implementation.
The subsequent provider addition, `recovered_impl`, consumes the existing
realization law; the held-out caller neither imports nor needs it.

The independent author's [unchanged sources and report summary](
../../experiments/observation-frontend/independent-caller/README.md) are retained
with a hash-checking replay. All three held-out positive contracts passed on
their first candidate attempts: a nested-record capturing closure, a dependent
payload/tag observation, and cross-module named composition. The stronger index
observer was correctly rejected. The replay passes the same baseline/candidate
values, both stronger rejections, and the 116-declaration trial audit.

The baseline needed manually supplied executable bodies, recovery reasoning and
a retained named composition when ordinary `Indexed.horizontal` failed to
compile. The candidate needed one typed observation declaration per case and
no caller-supplied extraction equations. The original numbered failures and
source snapshots remain under root's caller evidence directory; incorporation
does not rewrite the author's solutions or attempt history.

This is a small baseline-first trial, with no reported implementer assistance.
It does not measure general productivity, and its partial wall-clock intervals
are not complete active-author time. It supplies author evidence, not independent
acceptance. Publication at `f55480a3` subsequently passed both independent review
axes and the exact integrated audit of 4,842 modules; the
[acceptance receipt](https://github.com/VladimirMarko/conaled/issues/793#issuecomment-7518597809)
records the opaque-wrapper correction and final comparisons.

The bounded implementation supports retaining Lean as host and checker while
moving routine observation normalization into a declaration frontend. It does
not justify repository-wide migration, replacing the kernel, or a general
productivity ranking. Provider proof/setup cost, repeated caller work,
compilation, runtime and modeled algorithm costs remain separate. Wider
compatibility findings from #794 now support the
[bounded caller choices](../realization-callers.md); [#795's report](../../experiments/realization-costs/Decision.md)
records targeted cost and maintenance findings, with acceptance recorded in its tracker. Preservation and admission remain with
#235/#36/#481.
