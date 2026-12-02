# A face-family obstruction to restricted universal filling

The exact restricted original universal decoder cannot have a lawful Cartesian
filling. The checked theorem is
`Examples.RestrictedFaceFillingObstruction.no_universal_lawful` in
[RestrictedFaceFillingObstruction.lean](../../Examples/RestrictedFaceFillingObstruction.lean):

```lean
(F : Cartesian.Filling Examples.RestrictedIntegerComparison.universal) → ¬ F.Lawful
```

Here `universal` is exactly restriction of
`Presheaf.SmallUniverse.liftedDecode (𝟙 Presheaf.smallFamilyCodes)`.
This rules out the universal-admission route proposed in
[#688](https://github.com/VladimirMarko/conaled/issues/688). It does not rule out
comparison on a different jointly admitted domain, a different construction, or
the existing integer comparison.

## An originally admitted small family

[FaceClassifierFilling.lean](../../SquareKit/Internal/Cubical/FaceClassifierFilling.lean)
constructs `Presheaf.FaceClassifier.family Γ`. Its fiber at a cube of dimension
`n` is `ULift (Face.Carrier n)`, with the original face substitution maps.
These fibers depend on the cube; this is not a constant host-type presentation.

A section of this family determines a cofibration. The existing dependent
cofibration extension therefore extends a partial section. Its restriction
identity proves the boundary equation, and its reindexing identity proves
uniformity. Gluing the zero cap and tube gives `filling Γ`; `filling_lawful Γ`
proves the full original filling contract for every context and box.
`LocalFamily.ofNative` supplies the actual small-family code, and `decodedIso`
identifies its actual decoder with the face family. Neither filling nor decoding
is assumed from a caller.

## A compatible Cartesian box without a filler

Take a represented two-cube with coordinates `x,y`, variable source `x`, and
tube `x=y`. The cap value is the face `y=1`. Along the tube, the value is the
face `z=1`, where `z` is the filling coordinate. On their intersection both
values agree. `box` checks this compatibility at every generalized element;
`diagonal_formula` also identifies the tube with an actual finite Cartesian
face formula.

A filler would give a face `φ` on the represented three-cube. Naturality and
the two boundary equations would force its substitutions along

```text
cap  : (x,y) ↦ (x,x,y)
tube : (z,x) ↦ (z,x,x)
```

to be `y=1` and `z=1`, respectively. This contradicts the defining upward
closure of faces on partial assignments. The cap equation makes `φ` true at
`(unknown,unknown,1)`, hence at its refinement `(0,1,1)`. The tube equation
makes it false at `(0,1,1)`. `FaceExtension.no_face_extension` proves this
finite contradiction. `no_fill` derives it from an actual section satisfying
`box.Fills`; no extension of Cartesian cofibrations to original cofibrations
is assumed.

Thus `no_family_lawful` rules out lawful Cartesian filling of the restricted,
raised terminal face family. It uses the boundary clause of lawfulness alone:
even an operation satisfying every required boundary cannot exist here.

## Transfer through the actual classifier

`restrictedCode` restricts the original face-family code. `classifiedIso`
composes the actual decoding isomorphism, universe raising and restriction to
identify the pullback of `universal` with the counterexample family. If
`universal` had a lawful filling, reindexing along this code and transport through
that isomorphism would give the impossible filling. This proves
`no_universal_lawful` for the exact decoder, rather than merely a failure of one
construction strategy.

The theorem does not assert absence of a raw `Filling` record whose selected
sections fail its laws. It asserts absence of a lawful filling. The original
family remains lawfully filled and classified, so the contradiction does not
come from choosing a family outside the original universe.

## Consequences for the comparison programme

The [integer whole-line comparison](restricted-integer-native-comparison.md)
remains a positive checked control, including its complete witnesses, decoder
recovery and nonidentity substitution. It has a constant presentation and does
not satisfy the broader beyond-common-host comparison objective by itself.

The historical [prerequisite probe](restricted-decoder-prerequisites.md) is
retained with its original evidence. Its conditional `universalAdmission F hF`
API remains meaningful, but the required `hF` cannot be constructed for this
exact universal decoder. Further positive work under #688 must choose a domain
or construction compatible with this obstruction and still prove the promised
whole-line, witness, decoder and substitution comparisons. No equivalence of
universes, all-family restriction theorem or foundation migration follows.
