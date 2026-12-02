# Restricted integer line and universal decoder prerequisites

For [#702](https://github.com/VladimirMarko/conaled/issues/702), the actual
translation-by-1 Glue line has a natural constant-integer presentation. Its
Cartesian relative family therefore has a checked small presentation, lawful
filling and admission. Both endpoint decoders compare with independently admitted
Cartesian integers. Restriction of the supplied complete witness, converted to
the native Cartesian interface and conjugated by the carrier comparison, equals
the independently selected Cartesian translation witness.

The restricted universal decoder has small fibers but no constant-host
presentation. The subsequent [face-family obstruction](restricted-universe-filling-obstruction.md)
proves that it cannot have a lawful Cartesian filling. The retained historical
probe below records the earlier open prerequisite; its proposed universal-admission
route is now ruled out. The integer example does not meet
[#688](https://github.com/VladimirMarko/conaled/issues/688)'s beyond-common-host
acceptance criteria.

The integer successor is now a connected public example in
[RestrictedIntegerComparison.lean](../../Examples/RestrictedIntegerComparison.lean).
It constructs the endpoint-adjusted native whole-line 2-path, complete witness
recovery and substitution comparison; see the
[successor report](restricted-integer-native-comparison.md). The historical probe
and its limits below remain unchanged. This successor does not construct the
universal decoder filling.

## Source and replay

The [checked probe](restricted-decoder-prerequisites/probe.lean.txt) and
[successful output](restricted-decoder-prerequisites/probe.log) use source commit
`857dcc45ef22497e27963d37e6785bf69caba29b`, Lean `v4.35.0`, and its locked
Mathlib dependencies. The earlier [#697 report](native-coherence-contracts.md)
pinned `f0cac600a954fae4f340a9262ad732f6fbb30cc7`; this investigation uses the
current admissions and preserves its selected translation-by-1 witness.
The probe is an isolated research client, not a new integrated API.

From this source revision, with a private project build directory:

```sh
direnv exec . lake build Examples.NativeStructureCoherence SquareKit.Internal.Cubical.CartesianWitnesses SquareKit.Internal.Cubical.CartesianClassifierComparison
direnv exec . lake env lean --stdin < docs/research/restricted-decoder-prerequisites/probe.lean.txt
cat docs/research/restricted-decoder-prerequisites/probe.lean.txt docs/research/restricted-decoder-prerequisites/missing.lean.txt > /tmp/restricted-decoder-missing.lean
direnv exec . lake env lean /tmp/restricted-decoder-missing.lean
```

The last command deliberately fails at the two retained obligations;
[its output](restricted-decoder-prerequisites/missing.log) is negative evidence,
not a failed acceptance build. No heartbeat, recursion or global resource limit
is increased. The successful probe prints transitive axioms for its main results;
only `propext`, `Classical.choice` and `Quot.sound` occur. It contains no admissions
or new axioms. Import builds and probe checks validate this research artifact;
they do not claim an integrated-library acceptance run.

## The actual integer decoder

Write `P` for `Presheaf` and `C` for `Cartesian`. The probe selects
`Examples.NativeLatticeTransport.Presheaf.admission ℤ`, then the complete
`(Examples.NativeStructureCoherence.Presheaf.move admission 0 1).witness`.
Its forward map is `shift admission 1`. It uses
`P.SmallUniverse.NativeUnivalence.ua`, not a path postulated to transport by one:

```text
p = ua a a shift.hom E
B = P.SmallUniverse.liftedDecode (P.SmallUniverse.codeOfPath p)
R = C.relativeFamily B
```

`R` lives over `C.total (C.interval (C.restrict Γ))`. Its defining functor is
`intervalElements Γ`. This includes the Cartesian interval into the restricted
original interval context; `restrictFamily B` alone has the wrong base.
`integerSmall` evaluates the actual decoder's `decodePresentation` on these
interval elements, preserving each small fiber and both inverse equations.

The presentation calculation uses the actual Glue construction:

1. `fromAmbient` constructs all face values as `e.inv (A.map f a)`, including
   faces that become full only after restriction. Its naturality uses that of
   the inverse family map. `ambient_bijective` proves uniqueness using the
   compatibility equation and injectivity of `e.hom`.
2. `glue_unglue_bijective` passes through `Glue.familyIso`, so the calculation
   covers the strictified Glue family.
3. `boundaryIso` uses the actual `Univalence.boundaryMap`: the zero branch is
   the supplied isomorphism and the one branch is identity, with their actual
   decoder casts. `smallUnglueIso` passes through `Glue.codeNativeIso` and
   `Glue.codeUnglue_native`. It therefore concerns normalized Glue codes and
   their decoders, rather than a replacement family with convenient endpoints.
4. `chartShift` supplies the actual lowered integer isomorphism on each small
   chart. `integerUnglueIso` proves bijectivity of the existing native
   `unglueValue`, including its chart-base cast and universe lifts. Naturality
   is inherited from the existing native `unglue` map; no pointwise choice of
   unrelated identifications is substituted for it.
5. `integerPresentation` restricts this isomorphism along `intervalElements`
   and composes with the actual integer admission's decoder. Its target is
   the constant family `ULift ℤ` over the entire Cartesian interval context.

Consequently `admittedInteger` applies `LargeConstructors.construct` to
`integerSmall`, `presentedFilling integerPresentation`, and
`presentedFilling_lawful integerPresentation`. The result supplies the classifier,
actual decoding isomorphism, filling and lawfulness. The chosen filling is the
Cartesian presented filler; it is not asserted equal to the restricted original
universal decoder's selected filler.

The probe checks the native unglue endpoint equations: at zero the map is
`eqToHom (decode_zero p) ≫ shift.hom`; at one it is
`eqToHom (decode_one p)`. Thus the constant presentation uses translation by one
at its zero end and identity at its one end. It does not erase this endpoint
information. Independently, `endpointZero` and `endpointOne` compose the actual
endpoint decoder equalities with the original integer decoding and the inverse
of the independently admitted Cartesian integer decoding. These compare both
endpoint families to that independent decoder, without assuming equality of
universe codes or chosen fillings.

## Complete witnesses, recovery and substitution

`toNative` converts an arbitrary older `C.Equivalence f` to
`C.HomotopyEquivalence (C.restrictFamilyMap f)`. Its fiber contraction is the old
one reindexed along `(C.totalComparison B).inv`. The dependent family matches
the native `Homotopy.genericFiber`, including its native Cartesian paths. This
is a checked bridge, not an inference from restriction injectivity.

For the integer instance, `carrierComparison` identifies the restricted original
decoder with the independent Cartesian decoder. `transportedWitness` applies
`restrictEquivalence`, `toNative`, and native `conjugateIso`. `transported_map`
checks that its forward map is the independent Cartesian translation. Then
`full_witness_comparison` uses
`ClassifierComparison.DiscreteRecords.record_eq_iso` with the actual constant
integer presentation. The equality is between full dependent pairs of maps and
`HomotopyEquivalence` records, not just forward functions.

`inverse_comparison` checks the selected inverses. After aligning the forward
maps, `aligned_witness_comparison` gives equality of the entire witnesses; the
probe separately checks equality of fiber contractions' records and centers,
and heterogeneous equality of their contraction functions. The center's second
component is the right endpoint homotopy; evaluating the contraction at the
reflexive fiber point gives the left endpoint homotopy. Thus all their interiors
and generalized restrictions are retained. The native API does not expose
fields named `selectedLeft` or `selectedRight`; those names belong to the older
source-facing interface. This comparison does not replace these data with host
proof irrelevance: witness uniqueness is derived for the presented discrete
integer target.

`toNative_injective` recovers the older record by reindexing back along the
comprehension comparison. `native_restriction_recovers` composes this with
`restrictEquivalence_injective`, recovering the complete original witness from
its native restricted image. This is injectivity, not essential surjectivity or
an equivalence between universes. `interval_witness_comparison` reindexes the
full compared records along the nonidentity interval projection. It compares
these reindexed selections, not arbitrary freshly chosen witnesses.

## Historical universal decoder probe and unresolved box

The separate candidate is exactly

```text
U = C.restrict P.smallFamilyCodes
R_univ = C.restrictFamily (P.SmallUniverse.liftedDecode (𝟙 P.smallFamilyCodes))
```

`universalSmall` pulls back the original decoder's small presentation along
`C.elements`. `universePoint Unit` and `universePoint Bool` use actual original
admissions over the terminal context, evaluated at the zero cube. `fiber`
composes their actual decoding isomorphisms with `Equiv.ulift`.
`noConstantHost` proves that no `S : Type 1` admits
`R_univ ≅ C.constantFamily U S`: such an isomorphism would make `S` equivalent
to both `Unit` and `Bool`, forcing `false = true`. This rules out the presented
filling route used above, not all possible fillings.

The exact required input to `universalAdmission` is

```text
F : C.Filling R_univ
hF : F.Lawful
```

`F.fill` quantifies over every Cartesian context `Δ`, every
`p : total (interval Δ) ⟶ U`, every `φ : Subcontext Δ`, every variable source
`r : Term (interval Δ)`, and every compatible open box over `reindex R_univ p`.
It must return a section meeting the base at `graph r` and the entire tube.
Lawfulness also requires the existing `uniform` equation under every Cartesian
substitution. `Subcontext.toCofibration` supplies a finite local formula for
every Cartesian subcontext; the use of `Subcontext` in this API is not itself
an additional unproved Cartesian cofibration assumption.

The retained first unresolved test uses two interval variables. Let `Γ₀` be
the restricted terminal context, `Γ₁ = total (interval Γ₀)`, and
`Δ₂ = total (interval Γ₁)`. `r` is the first variable, `s` the second, and
`diagonalTube = intervalEq r s`. For arbitrary
`p : total (interval Δ₂) ⟶ U` and
`b : OpenBox (reindex R_univ p) diagonalTube r`, the missing judgment is

```text
{ t : Term (reindex R_univ p) // b.Fills t }
```

The failed file retains this typed goal. Its preceding bounded attempt passes
the original `NativeDecode.filling (𝟙 smallFamilyCodes)` directly; Lean rejects
the original `Presheaf.Filling` where a `Cartesian.Filling R_univ` is required.
The original API accepts original cofibrations and fixed-zero-source boxes.
Restriction of families alone supplies neither the needed extension of target
box data to that API nor the variable-source operation.

The checked `diagonal` duplicates the first variable.
`diagonal_not_full` checks that the two independent variables do not already
satisfy the tube. `diagonal_tube_top` proves the pulled-back tube is the whole context. The probe
instantiates `hF.uniform` with this substitution, retaining the actual reindexed
box and variable source. This exposes a consequential equation any construction
must satisfy. It does not construct `F`, and solving this one box pattern would
still leave uniformity and the other quantified boxes. This historical probe contains no nonexistence theorem. The integrated
[successor](restricted-universe-filling-obstruction.md) proves nonexistence using
an actual originally admitted small family and an unfillable diagonal box.

## Next selected comparison and prerequisite

For the integer line, let `K = admittedInteger`, `κ = K.code`, and
`cε = endpointSub ε ≫ κ`. Let
`jε : liftedDecode cε ≅ liftedDecode targetAdmission.code` be the composite of
`K.decoding` restricted to endpoint `ε` and `endpointZero` or `endpointOne`.
Set `q = pathOfCode c₀ c₁ κ rfl rfl`. Choose complete witnesses for `jε` using
native `ofIso` and the actual target native decoder filling. The next whole-line
comparison has exact endpoints

```text
reverse (ua j₀) ⋆ q ⋆ ua j₁,     ua targetShift targetWitness
```

with fixed parentheses. It must construct a native 2-path, compare its decoded
line using `K.decoding`, and retain the selected path-to-equivalence roundtrip
and the full witness comparison, including recovery. Reindex the line, decoder,
endpoint isomorphisms and full witnesses together along the nonidentity interval
projection, then compare with the independently reconstructed route using the
existing substitution comparison paths. This whole-line 2-path is not constructed
in this probe. The proved constant presentation establishes that this successor
is decoder/witness interoperability, not beyond-presentation progress for #688.

The historical universal route required the displayed diagonal box filler,
extended to a single lawful `F` with the full quantified uniformity contract.
The checked obstruction now rules out this premise. Conditionally, `universalAdmission F hF` gives the precise classifier
`κ = universalSmall.code F hF` and decoder
`universalSmall.nativeIso F hF`. A bounded successor may then select an original
ua line, pull this decoder comparison back along its restricted code and interval
inclusion, and compare it to the independently admitted target ua line with
complete witnesses. Do not infer that comparison merely from the classifier.

The primary-source check supports this separation. Angiuli et al.,
[Syntax and Models of Cartesian Cubical Type Theory](https://www.cs.cmu.edu/~rwh/papers/uniform/uniform.pdf),
Theorem 2, classifies families already equipped with diagonal Kan composition
and assumes cofibrations closed under interval equality, disjunction and
interval quantification. It does not construct this repository's restricted
original decoder filling. The manuscript downloaded for this investigation has
SHA-256 `ea235cf09eae29d3859f31976bc43a939a6565410ff4117addb99d0602c213a3`, matching
#697's source pin. No generic universe map, all-family restriction theorem or
foundation migration follows from these checked results.
