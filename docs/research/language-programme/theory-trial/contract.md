# What a theory file certifies

Retain the file as a bounded client and iterate on the evidence it exposes. The reusable result is comparison of two interpretations on related inputs. Keep finite tables, equality of natural labels, one common carrier and the two input slots in the specialization. No adoption decision about syntax or general dependent judgments follows.

## Strongest evidence

The local tests are exact for the stated open-term property. In [the converse](../../../../Examples/TheoryClients.lean) Lean checked `Preserves σ o L R ↔ Laws σ o L R` for arbitrary models, views and vocabularies of this fragment. For sufficiency, `Examples/FiniteTheory.lean` lines 115–124 applies the general `FirstOrderRelations.eval_related` from `SquareKit/FirstOrderComparison.lean` lines 33–75, using the stack correctness equation at each endpoint. For necessity, apply preservation to a primitive with unit, the last variable or the pair of input variables. Unused slots can be filled with 0 because the carrier is nonempty. This works for every pair of related environments, including illegal choices. Restricting the input domain or testing just one program would lose the argument. This is a result about typed terms, with no assumption that all those terms are spellable in a file.

The same client proves `related_legal`. For the selected program, two separately legal inputs with matching state and choice labels yield legal outputs in their own fibers with equal labels. Apply the same-input guarantee twice for the ranges and its universal part once for comparison. Neither consequence needs new proof fields. Equality of the two fiber sizes does not follow. In [route.theory](../../../../experiments/theory-files/route.theory), states 0 and 1 have the same label and limits 1 and 2.

## A route can skip an illegal intermediate answer

[Counterexample.lean](../../../../experiments/theory-files/Counterexample.lean) proves together that route ac is certified for pick and its first edge ab is not. This is a limit of the stronger reading, consistent with the documented endpoint checks. The file has three states and limits 1, 2, 3. Unary f is constantly 0 in A and C and constantly 1 in B. The coarse labels are 0, 0, 1. Both adjacent primitive comparisons hold. At (0,0) the middle output 1 exceeds the allowed maximum 0. At (1,0) even B is legal and the coarse sample agrees, yet comparison ab fails its universal B range check. The exact labels separate A and B legally there. The refutation at (0,0) is correctly refused.

`Examples/TheorySource.lean` lines 105–111 joins model names and observations. `Examples/TheoryReplay.lean` lines 25–61 requires primitive laws on each edge and closure of the selected program at both endpoints. The middle is used by transitivity on total terms. An author who needs a pipeline of lawful selections should additionally check closure at each middle model, or compose certificates for each edge. Preserve the current endpoint option. For a fixed view and matching model, no extra transitivity field is needed. Arbitrary relations would require their own composition argument.

The smallest useful change is to state the scope beside the generated evidence and offer a named theorem for a failed obligation. The generic `reject_missing` in the counterexample shows how. Distinguish this from a legal distinguishing input. In `scripts/Theory.lean` lines 56–66 the latter emits a theorem of negated certification. The witness appears in its proof and can be exposed separately as `different ... = true` for reuse. This boolean checks evaluation, both legal outputs, the input and unequal labels (`Examples/TheoryReplay.lean` lines 109–154). The stack connection is `run_eq`. A successful sample alone discharges neither universal requirement.

## Substitution and source identity

The program old shadows x in a let and returns v. Substituting (f:v, x) produces new. At (1,0) A returns 1 in Fin 2 for new. Calling old at the transformed input (0,1) fails admission. The route certificate for new still replays. `FiniteTheory.run_substitute` proves simultaneous substitution on total terms using the library substitution theorem under binders. `TheorySource.lean` lines 77–90 and 115–118 build the terms. Rechecking the new selection is not a proof that the substitution maps legal environments to legal environments. For that additional application require the transformed choice below the transformed state's limit for every legal input, separately per interpretation. The pattern of `Display.Map.valid` in `SquareKit/FirstOrderDisplay.lean` lines 14–26 uses natural values and syntactic bounds, so direct reuse for finite carriers and external limits needs an adapter. Transporting an old output bound back to the original state would also need a bound comparison or a new check.

The replay checks the embedded string against the included source and reduces the actual parser and resolver. It does not check an independent specification of name resolution, printed comments or the author's intended table order. Test a nonsymmetric binary table under nested shadowing against independently calculated outputs next. Include an all-zero limit control for vacuous closure and expose usable inputs separately if required.

## Reproduction and limits

Base 75473bc8c787cb88b35ccbb9ccdcf363cf57931d, snapshot 236a2e73070a8c0c062e17ee440e8c60c42f4490. Compared the five Lean sources from the brief byte for byte with the checkout. From the root with prebuilt modules use

```bash
lake build Examples.TheoryClients
lake env lean -EhasSorry experiments/theory-files/Counterexample.lean
```

Frozen commands took about 1.6 seconds each and the three separate generated proofs took 4.8–5.1 seconds each with 45-second caps. All three replays passed. The extra direct negation proof hit maximum recursion depth at the concrete evidence projection with default settings and a local 1024 attempt. Moving that step to a lemma over arbitrary strings passed with defaults. The axiom prints for the final supplemental results list only project-permitted axioms. No exhaustive audit or shared build was run.

I saw the shared brief, prior coordination context, candidate guide, signals example, repository guidance and sources. No other assessment was read or discussed. These isolated checks measure neither general author effort nor configuration, independence or token cost. The recommendation rests on local proofs and examples only.
