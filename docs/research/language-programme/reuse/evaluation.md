# Evaluation for #1028

Keep explicit fusion as the control. Try omitting equality endpoints first. Test equality on generators separately as a way to prove fusion once. The existing clients already share that proof. Shortening its derivation can leave every subsequent use unchanged.

## What the baseline buys

At `d3760443`, `experiments/expressions/semigroups/Direct.lean` lines 10–38 use bundled maps, inferred arguments, extensionality and rewriting together. They omit the general fusion theorem. Likewise `finite/Semantics.lean` proves detection for a particular window. In `finite/finite.forms` lines 17–33, `recover` needs an arbitrary operation, preservation and reflection at one word. Requiring an associative target, global injectivity or decidable equality there would change the task. Neither direct file gives a matched cost control.

I parsed the pinned forms with `scripts/forms.py`. Count every identifier occurrence in the last field of each proof, including binder annotations. In `chain`, count the three expressions after the carrier as endpoints, in `symmetry` the two, and in `congruence2` the four after the operation. These positions are disjoint in the rows below.

| Proof | Body | Endpoints | Identifiers in fusion calls |
|---|---:|---:|---:|
| fusion | 145 | 79 | 0 |
| factors | 23 | 0 | 23 |
| commute | 109 | 69 | 16 |
| recover | 105 | 68 | 26 |

The two calls in `recover` repeat ten identifiers apiece before the preservation proof and tree. Even eliminating both prefixes leaves all 68 endpoint occurrences. These counts measure exposure. Some endpoints may be needed to constrain elaboration or to explain the argument.

## A discriminating trial

1. Freeze statements, assumptions and explicit reference proofs. Cross induction and generator equality with explicit and assisted applications. Preserve the same public fusion contract in all four. Record any direct bypass separately. Compare both pairs within each row and column. A smaller benefit from assistance once induction disappears is evidence of overlap.
2. Charge each route once for new exports, adapters, law packaging, inference rules and validation. Then report cumulative and marginal costs through `factors`, `commute` and `recover`. Count authored proof steps by role, repeated arguments, hints, imports and changed declarations. Show generated terms separately. Time expansion, Lean checking and fidelity checks separately with fixed imports, fresh outputs and equal limits. The original semigroup replay checks the translation twice and builds a comparison.
3. Freeze the first client and tools before revealing a change. Reversal is an exposed regression. Record first failures, diagnostic location, attempts, repair edits and any changes to frozen inputs. Have a fresh author try an unrelated predicate outside homomorphism equality with the same assistance. Mark inapplicable cells. If omitted arguments return as hints on the changed and unrelated proofs, withdraw the claim of recurring savings. Keep an improvement where its saving survives reuse and repair. Report any setup cost still unpaid.
4. In a separate fault test give the preservation witness a second name of the same type. Redirect only the second use in `recover`. Demand Lean acceptance, rejection against the original selection and acceptance on explicit reselection. Compare the ordered installed references against an independently fixed expansion. Replaying the producer alone misses a consistent mistake. As in #1021 and #1024, distinguish checking explicit output from validating the proposed omissions and associating captured records with the intended files.

I saw the shared brief, issue and prior project coordination. I inspected the pinned sources and reports independently and ran the source count only. There was no Lean replay or fresh author trial in this assessment.
