# Witness-convolution comparison probes

These are the final checked probes from the three independent design assessments
for #686, preserved byte-for-byte. They record mathematical results and alternative
encodings; they are not imported by `SquareApplications`. The adopted interface
and its integrated recovery theorems are described in the
[design comparison](../../docs/research/witness-convolution.md).

## Reproduce

Use the repository development environment and private project build outputs:

```sh
direnv exec . lake --no-cache build Examples.WitnessConvolution Examples.RelationalConvolution Applications.AD.Jets
direnv exec . lake env lean -EhasSorry experiments/witness-convolution/ContractProbe.lean
direnv exec . lake env lean -EhasSorry experiments/witness-convolution/RecoveryProbe.lean
direnv exec . lake env lean -EhasSorry experiments/witness-convolution/NatCoalgebra.lean
direnv exec . lake env lean -EhasSorry experiments/witness-convolution/JetsPositions.lean
```

All four checks passed after preservation on 2026-11-29. Their selected transitive
axiom queries report only `propext`, `Classical.choice`, and `Quot.sound`.
These checks supplement the integrated build and exhaustive proof audit; they
do not substitute for them.

## Results and limits

| File | Checked result | Limit |
|---|---|---|
| `ContractProbe.lean` | Multiple unit labels; infinite parse fibers at the existence interface; zero-weight and zero-divisor failures; an altered shuffle reassociation preserving ordered factors and weighted associativity but violating a unit triangle. | The canonical shuffle triangle is checked at one input only. No universal triangle or pentagon theorem is supplied. |
| `RecoveryProbe.lean` | Finite-fiber recovery; three word encodings; position/append-fiber equivalence; native `Concat`, nullable and derivative comparisons; executable function-valued letters; shuffle cons equation. | This is the assessor's comparison implementation. The adopted modules reuse the duplicate-free native splits route and additionally supply monoid reassociation and units. |
| `NatCoalgebra.lean` | Actual `Coalgebra ℕ (M →₀ ℕ)`, its three laws, `Coalgebra.Repr`, arbitrary-semiring coefficient equality, and Mathlib's convolution semiring with matrix products in both orders. | Explicitly selects the intended coalgebra structure. No public bundled function-semiring equivalence or morphism adapter. Three tensor proofs use declaration-local elaborator transparency settings. |
| `JetsPositions.lean` | All-order subset/binomial identity over any semiring; specialization to polynomial `Jets.jet_leibniz`; shuffle length-two identity. | The all-length equivalence between shuffle colourings and position subsets is not proved. |

`RecoveryProbe.lean` retains two harmless tactic-style warnings in the original
assessor source. The adopted code uses the corrected style.

## Source versions and identity

- Lean: `leanprover/lean4:v4.35.0`.
- Mathlib: `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- Whole-task repository base: `e1b2c1f0f606e45221d2a4109f07c988e42af99e`.
- Independently assessed four-module design snapshot:
  `07e8c7d99255295bc167d15a0f044dce7a6a2c18`.
- The probes were subsequently rechecked against the integrated word/shuffle
  candidate using the commands above.

SHA-256 of the preserved sources:

```text
4aa7c67d2ce42dafb7daa94e394474fda66ab9b8d11ac7e34195880295db34d5  ContractProbe.lean
f14ab50ee2c5838f799b380a4899dd94cdcc68847c2a9b26cc8c911020e02c70  RecoveryProbe.lean
7ecaea313cd141393055306dd65275f2ce848acf0ff0af90460c5648cfd1bfcb  NatCoalgebra.lean
69c59b2066f8feacda90cc06a19aa987a41bc1a88a6bdaa48a532b657ad01c3b  JetsPositions.lean
```
