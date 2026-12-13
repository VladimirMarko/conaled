# Can finite proof search save the author work?

For [#869](https://github.com/VladimirMarko/conaled/issues/869), **keep
the direct proofs**. All three independent trials found the direct control
cheaper to set up. One change to the available facts let a new author use
a different proof without editing the request. They paid for that flexibility
by anticipating the conversion. No measured productivity gain justifies a
new language primitive.

The most useful distinction was between resolving obligations, finding a
term that has the right type and recovering the requested observation.
A closed suggestion for the first projection can print the second projection.
Both have type `Nat × Nat → Nat`. Testing the law on (0, 1) separates them.

## Replay

From the project development shell at the repository root, use

```sh
lake build Examples.SharedSigmaFilling Examples.CartesianSmallFamilyClassification \
  SquareKit.Internal.Cubical.SmallFamilySubstitution Examples.SmoothConstructorCode \
  Examples.SmoothIndexedTree Examples.SmoothMixedCodes Examples.NonCubicalClassification
lake env bash experiments/recovery-search/replay.sh
```

The [driver](../../../experiments/recovery-search/replay.sh) prints a
temporary directory. Set `out` to that path. Inspect `$out/trace` for the
selected goals in preorder and the remaining occurrences of premises.
Inspect `$out/DerivedNative.log` and `$out/DerivedMixed.log` for explicit
Lean applications with universe arguments. Edit the generated source
and rerun without loading discovery, for example

```sh
lake env lean -EhasSorry "$out/generated/DerivedMixed.lean"
```

The driver also expects two type errors. Inspect `BadType.log` for the
wrong domain on line one and `BadLaw.log` for the failed equation on
line two. The first projection passes both checks.

## What the author defines

We [froze the observations](../../../experiments/recovery-search/observations.md)
against the [direct clients](../sum-recovery.md). The
[embedded language](../../../experiments/recovery-search/Discovery.lean)
has text, an outstanding goal, and concatenation. An author chooses a
type of goals with decidable equality and a finite ordered list of rules.
At every request the evaluator expands each matching conclusion within
the depth bound, minimizing the number of outstanding premise occurrences.
Earlier rules win ties. A leaf at depth zero stays open. A missing goal can
mean insufficient depth, a missing rule or a missing hypothesis. This
does not prove impossibility or minimality among mathematical assumptions.

For any predicate on goals that validates every rule, `Answer.correct`
derives the requested obligations from the residual ones. Its proof
composes the two proofs for concatenation and applies the rule implication
at each expansion. `Answer.closed` specializes this to no remaining
premises. The theorem deliberately quantifies over predicates. We supply
no validity proof for the whole sum inventory. Even a proof that a
suitable witness exists need not identify the printed witness.

The [sum rules](../../../experiments/recovery-search/Rules.lean) are
ordinary library data. The [fixture adapter](../../../experiments/recovery-search/Generate.lean)
assigns names to requests and replaces the selected bodies of the pinned
declarations. It assumes blank-line boundaries and a last assignment
delimiter. Review the difference against the original sources when
changing a fixture. It is a test adapter for these declarations only.

* The author fixes the telescope, the constructor, the chosen local
  operations, the substitution maps, the desired statement and the
  correspondence between names and roles. The inventory author supplies
  library names, the direction of comparison, syntax for applications
  and the proof decomposition. Selection matches roles within **one**
  such telescope. It cannot infer roles from a new Lean declaration.
* A single request for `recovery` has two routes. With a local family
  and the box parameters, the native route derives the map on elements,
  restricts the decoding isomorphism and specializes the original filler
  comparison after rewriting the restricted filling. With the mixed
  classifier and two component squares the other route pastes vertically,
  precomposes the classifier and pairs the two preservation projections.
  The [controls](../../../experiments/recovery-search/Controls.lean)
  check which route was used. Ordinary Lean infers implicit arguments,
  levels and conversions and checks every emitted proof anew.
* Prepending `expandedPatch` replaces the projection with the symmetric
  pasting law followed by congruence of patch restriction. Inspect
  `Alternative.lean`. It also reconstructs the generic specialization
  from the two local bounds and decoder operations. No search through
  the imported environment or new classifier theorem is involved.

Lean supplies functions, binding, inductive data, equality, universes,
elaboration and the kernel. The evaluator and printer are ordinary Lean
programs. The shell, adapter and user expressions are trusted as local
code and for faithfully selecting the intended source and statement.
A successful search grants no logical authority. Replaying source still
uses ordinary elaboration, reduction, tactics and imported declarations.
There is no new kernel extension, authenticated source link or sandbox.

## Which observations survive?

[Native](../../../experiments/sum-recovery/Native.lean) uses small
contexts and fibers at u and codes one level higher. The comparison
runs from decoding the moved code to restricting the chosen sum.
Its two projections compute at the image element, including the
heterogeneous second equality. Identity and pasting compute by reduction.
The code law orders the raised maps as τ then σ. The De Morgan example
separates the branch sizes after doubling and incrementing in opposite
orders. The Cartesian example separates the cap substitutions and checks
the entire output in the presence of the supplied cap. Neither proof
reconstructs an interior from endpoints.

[Mixed](../../../experiments/sum-recovery/Mixed.lean) works in
`Ordinary.{u}`. For the generic sum instantiate this at u+1 with
u-small fibers. The author supplies the original local code and the
two input squares for each substitution. `LocalCode.pre` pastes the
vertical composite horizontally with that code's square. Two steps give
the bottom map τ followed by σ followed by the original code and the
top map l followed by j followed by the original comparison. Composition
and patch each use their own paste law to compare with one restriction.
The identity control uses the two unit laws.

[Pending](../../../experiments/recovery-search/Pending.lean) tests two
different omissions. With just small fibers, lawful composition and a
pullback square, `filled` selects filled classification and precomposition.
With a display code for the chosen sum, `composition` still recovers
its operation. A request for both observations leaves the equation
`Q.patch.pull d₀.square = (P.sum R).patch` open. Supply it as `hp` to
construct a local code and check `upgrade`. This does not assert that
no other local code exists.

The weak inventories leave a choice and an equality of choices open.
The [original counterexamples](../../../experiments/interpretations/Replay.lean)
supply independent mathematical reasons to reject universal reconstruction.
At the empty stage two choices on one projection differ. Two sections
agree at both endpoints while a fresh arrow separates them. The residual
premises describe these particular recipes only.

## Independent trials and decision

The [brief](../../../experiments/recovery-search/brief.md) and
`Discovery.lean` were fixed before dispatch. The SHA-256 of the latter was
`6ade1916b37a3b9dae0c6c2c0870062a075aedf949d9a5c52571fb042df42da4`.
Three fresh agent contexts saw their own assignments and shared repository
evidence. Each reported working without seeing the other drafts. This does
not establish independence of training or measure human programming time. All three ran with
inherited Codex defaults in fresh contexts, the shared brief, one
assignment each, the frozen engine, repository examples and guidance,
Lean 4.35.0 and default Lean budgets. No additional trial budget or
coaching was assigned. Exact served model, model revision, effort,
operator overrides, per-author resource ceilings and consumption were
unavailable for all three. The repository defaults cannot establish
those runtime details.

The reports retain the original names. After the trials we normalized
only spelling in the four Lean sources below. To reproduce the engine
digest, run `sed 's/Requires/requires/g' experiments/recovery-search/Discovery.lean | sha256sum`.

| Source | Trial spelling | Published spelling |
|---|---|---|
| Engine | `requires` | `Requires` |
| Zipper | `emittedAfter`, `restrictedAfter` | `emitted_after`, `restricted_after` |
| Host search | `usingPre`, `nativeSearch`, `preComp`, `prePatch`, `inferSquare` | `using_pre`, `native_search`, `pre_comp`, `pre_patch`, `infer_square` |
| Boundary | `first`, `existsFirst` | `IsFirst`, `ExistsFirst` |

* [Unfamiliar construction](../../../experiments/recovery-search/author/report.md).
  The author restored a list zipper with the same value at positions
  0 and 2. Direct simplification took one tactic. An explicitly selected
  expression used four rules. A fifth rule converts a permutation into
  a length equality. After exchanging the available length fact for a
  permutation, this extra route worked with an unchanged request. The
  explicit version required repair. The ordinary simplifier still had
  its full inventory, so the report also compares restricted rewriting.
* [Host search](../../../experiments/recovery-search/host/report.md).
  Two typed lemmas let Lean infer the square and code directly from
  the mixed goal. Reversing the conjunction leaves that search unchanged.
  The goal itself already includes the paste. Omitting one lemma leaves
  a typed patch obligation. This is a genuine advantage over assigning
  string roles manually. It requires two extra statements and proofs.
* [Evidence boundary](../../../experiments/recovery-search/boundary/report.md).
  The author proved the validity predicate even for arbitrary projection
  strings. We then automated replay of all three outcomes against a fixed
  observation. The trace records goals but cannot distinguish all tied
  rules. Preserve the exact term for review.

The [explicit request baseline](../author-defined-interpretations.md#requesting-a-proof)
takes a goal family, input and chosen proof function. It still requires
the proof function on every new problem. The direct native change takes
one rewrite and one application per model. The mixed control `using_pre`
pairs two projections of one pasted code. Explicit component transport
in `changed` also needs an equality of operation records. None of these
costs disappear by recording the same mathematics in the inventory.

Charge the following mathematical setup to **both** approaches.
These counts are direct obligations at the helper boundary. They omit
the transitive library dependencies and do not equate proof difficulty.

* Each native model supplies a chosen lawful sum and its decoding
  isomorphism. Moving its whole filler uses two prior theorems per
  model, `decodedLocalFilling_reindex` and `decodeCodeIso_fill`.
  That is four prior compatibility proofs across
  [De Morgan](../../../SquareKit/Internal/Cubical/SmallFamilyClassification.lean)
  and [Cartesian](../../../SquareKit/Internal/Cubical/CartesianSmallFamilyClassification.lean).
  Each client also instantiates the shared successive-code law.
* A [mixed local code](../../../SquareKit/Internal/Cubical/SmoothDisplayCode.lean)
  supplies one classifying square and two recovery equations.
  The short helper already paid for preservation of those two
  equations under precomposition, one each in `DisplayCode.pre` and
  `LocalCode.pre`. Repeating the step reuses those proofs and still
  needs two paste comparisons for the single-restriction result.
* In the [packet comparison](interaction.md), equal target trees
  suffice after paying for one left inverse (`recover_fields`),
  correctness of each of the two programs and one shared
  [`Program.eq_of_target_eq`](../../../Examples/OpenPacket.lean)
  proof. Its four proof lines evaluate the target, invoke correctness
  and recovery on each side and extract equality. The subsequent
  comparison can be one application to reflexivity. A recipe calling
  that helper inherits every one of those costs. Endpoint evaluation
  has no such left inverse on the sections separated above. Adding a
  rule to promote endpoint equality would make an invalid inventory.

The implementation adds 89 lines for the search language and examples,
89 for the sum rules and inputs, and 77 for emitting clients and probes,
counting blank lines and comments. This is additional to the existing
constructor and recovery proofs. A repeated call needs the chosen
inventory, depth and goal. The driver binds those names to six declarations
per native model and three mixed declarations. The shared two-step
proof expands the two squares repeatedly. The direct proof instead names
them once. The first implementation needed an explicit equality transport
in the rule proof and a repair to a reserved identifier in the adapter.

One run on Lean 4.35.0 with built imports gave these profiler counters
in milliseconds. Type checking includes kernel work. Categories can
overlap. These figures exclude imports, running discovery and author time.
Generated clients include the surrounding fixture and diagnostic printing.

| File | Elaboration | Type checking |
|---|---:|---:|
| Search language | 58 | 31.6 |
| Sum inventory | 26.3 | 0.686 |
| Request controls | 14.3 | 296 |
| Fixture adapter | 3.56 | 1.34 |
| Native direct / generated | 574 / 552 | 741 / 765 |
| Mixed direct / generated / replacement | 48.6 / 58.8 / 60.4 | 7.44 / 7.22 / 7.06 |
| Partial input direct / generated | 25.1 / 24.3 | 3.97 / 3.57 |
| Zipper trial including both versions | 110 | 64.8 |
| Host search including controls | 63.7 | 11.2 |

Retain inspectable suggestions for experiments with changing inventories.
Use the direct helper in ordinary clients. An unchecked boundary between
role names and the typed observation is the main obstacle to greater
reuse. [#920](https://github.com/VladimirMarko/conaled/issues/920)
tests whether typed rules and independent replay can keep that connection
through editing. [#906](https://github.com/VladimirMarko/conaled/issues/906)
should compare recovery against a direct preservation proof for a cursor
whose position matters even when two stored values agree.
