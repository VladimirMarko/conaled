# Native structure-map naturality

Use the separate original and Cartesian interfaces for selected pointed-endomorphism
naturality. They retain the selected constructions and supplied witnesses, while
removing the group-nerve constructions from the generic proof's import closure.
The bounded shared retagging trial is retained as a checked example; it does not
replace the model-specific seed proofs.

## Contract and entry points

The [original interface](../../SquareKit/Internal/Cubical/NativeStructureMapNaturality.lean)
and [Cartesian interface](../../SquareKit/Internal/Cubical/CartesianNativeStructureMapNaturality.lean)
provide the same mathematical operations in their respective
`StructureMapNaturality` namespaces:

- `structured` packages the supplied map, complete equivalence witness and
  preservation path. `structured_record` recovers the entire carrier record,
  including its contractions. `path_selected` identifies `path` with the actual
  selected structure-identity forward map applied to that input.
- `reindexPath` substitutes a whole native path, including its interior.
- `Naturality` names the native higher-path type comparing substitution of the
  selected output with the selected output on substituted inputs. `naturality`
  constructs that cell without additional seed, preservation-input or
  witness-reordering premises.
- `naturalityOfBodies` accepts independently presented paths and their body
  observations against the canonical endpoints. It constructs a native cell
  between those paths; it does not assume host equality of the two outputs.

The inputs are a small-family code `a`, an endomorphism `f` of `liftedDecode a`,
its supplied `HomotopyEquivalence` record `E`, two points `s,t`, a preservation
path `P` from `f(s)` to `t`, and a substitution `σ`. The points may differ. The
contexts have universe level `u+1`, while the small-family code has level `u`.
This does not provide arbitrary decoder admission, a result for two unrelated
codes, or naturality for every structure description.

## What moved and what remains separate

The [selected-path constructors](../../SquareKit/Internal/Cubical/StructureMapNaturality/SelectedPaths.lean),
[native square and triangle proofs](../../SquareKit/Internal/Cubical/StructureMapNaturality/Triangles.lean),
[recovery substitution](../../SquareKit/Internal/Cubical/StructureMapNaturality/Recovery.lean)
and [pointed substitution](../../SquareKit/Internal/Cubical/StructureMapNaturality/Substitution.lean)
are actual generic definitions extracted from the mixed group files. Their names
remain available through the old aggregate imports. The Cartesian extraction
from `FullPointed` includes only the supplied endpoint constructor and its
observation; its Malcev correction and whole-line construction remain with the
group consumer.

The existing generic proof modules under
`Examples/RestrictedGroupNerveNaturality` retain their paths and declaration
names. Their graph-entry imports now use the generic base. Thus mathematical
dependency separation is achieved without relocating the whole proof package
into `SquareKit`. The public wrappers alone would not have removed the original
coupling. The combined generic square/triangle base still contains machinery
for both models; this change does not establish a minimal single-model import
closure.

Original reversal precomposes a path with the reversed interval. Cartesian
reversal uses a selected lawful filling and observes the opposite slice of a
filled square. Its seed comparison retains the corresponding filling-transport
obligation. These selected operations remain distinct. Code-change and full
witness comparisons used to rebuild the group data also remain explicit;
reindexing a supplied record is not substituted for an independently rebuilt
record merely because its forward map agrees.

The [group substitution client](../../Examples/RestrictedGroupNerveNaturality/Comparison/Substitution.lean)
uses the public interfaces through its named source and target adapters.
Its Group hypotheses, nontrivial preservation loops, independently rebuilt
witnesses and selected cross-model pasting remain. The separate CommGroup
assumptions of the Malcev comparison are unchanged. Both
[whole recoveries](../../Examples/RestrictedGroupNerveNaturality/Comparison/Recoveries.lean),
the [integer shift](../../Examples/RestrictedGroupNerveNaturality/Comparison/IntegerShift.lean)
and the canonical-point non-presentation control remain available.

## Shared proof trial and decision

Three independent initial assessments agreed on preserving the full supplied
witness, selected operations and complete caller contract. The contract and use
assessments favored separate APIs; the alternatives assessment requested a
bounded shared derivation before deciding.

The [checked observation trial](../../Examples/NativeStructureNaturality/ObservationTrial.lean)
derives transfer of an arbitrary dependent higher relation from an indexed path
carrier, body observation, endpoint observations and injectivity. Both native
adapters instantiate it using their existing path-body laws. It assumes no
structure-map naturality field and uses no reversal operation.

This shares the endpoint-recovery and injectivity argument. It also
requires explicit carrier, observation, endpoint, injectivity and higher-relation
arguments in each adapter, replacing two short native proofs. It removes no
mathematical caller obligation and does not share the central seed/preservation
assembly. For these two clients, retain the separate production proofs and the
trial as an example. A larger common semantic calculus is neither adopted nor
ruled out: it would need to derive more of the central proof while reducing
adapter work and retaining the Cartesian filling choices.

## Clients, dependencies and elaboration

The [Boolean client](../../Examples/NativeStructureNaturality.lean) constructs an
admitted Boolean swap in each model, with false as its source and true as its
target. Its named input stores every field, including the complete `ofIso`
witness. The checked observations read false and true, reject an unchanged
false target, and recover the selected carrier record. The interval-projection
specialization exercises substitution without claiming equality to a separately
reconstructed Boolean admission. The group client supplies the complementary
nontrivial-loop and independently rebuilt-data cases.

Before extraction, both clients were checked against pinned commit
`68a9265964902bb69a21330c3a76d5a454594d95`. The pinned Lean header parser counted
local transitive imports as follows, including each entry itself:

| Entry | Before | Extracted public entry |
|---|---:|---:|
| Original complete generic naturality | 291 | 253 |
| Cartesian complete generic naturality | 280 | 244 |

Neither new public entry nor the combined Boolean client imports the group
comparison, group recovery, group substitution, restricted integer comparison,
or either groupoid-nerve module. Generic proof files retaining the historical
`RestrictedGroupNerveNaturality` directory name are included in these counts.

The moved-module metadata contains 518 kernel constants. Of these, 516 retain
exact declaration names, universe parameters and expression types after erasing
binder names and expression metadata; the other two are new generated proof
auxiliaries. No public declaration type differs. This comparison preserves all
constants occurring in types and does not unfold or weaken their contracts.

The baseline used Lean 4.35.0 with its pinned dependencies. Direct concrete
applications that exposed the closed admission and witness construction exceeded
the default 200,000-heartbeat elaboration limit. The successful baseline used
an explicitly typed generic result and a generic admission-to-input constructor,
then bound the concrete admitted input before applying naturality. The retained
client uses the same boundary; no heartbeat limit was increased. Sequential
cached-dependency checks of the baseline package and extracted public client
both pass with the same compiler and default limits. Other host builds were
active, and the client surfaces differ, so these observations support no speed
comparison. This is an elaboration and interface observation, not mathematical
noncomputability.
Interrupted or differently scheduled compilation runs are not comparable timing
measurements and support no speed claim.

Generalizing all selected group universes, naturality of the recovery two-cells,
and comparisons of arbitrary native objects remain separate tasks. This
extraction does not change the dependent-associator, overlap-completion or
source-language obligations tracked independently of #799.
