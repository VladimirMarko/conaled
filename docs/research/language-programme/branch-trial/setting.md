# What can an existing setting recover?

**Keep the local extension for native judgments.** Use the existing display library as a comparison for execution and substitution. It can type the flag, zero and conditional in a finite setting and even distinguish nested syntax. The reason to extend the native theory is to obtain the branch *inside* its open typing, equality and translation judgments.

## Positive comparison

I checked a Lean specialization using `Examples.ChoiceSubstitution` at `e7e1f170`. Take any `FirstOrderCompiler.Display` G over #908's primitives, any scalar expression k there and a section f of constant bound 2. In the vocabulary of `Examples/GuardedChoices.lean`, define the expression recursively by

```text
tree k f keep        = k
tree k f zero        = zero
tree k f (ifSet y n) = mux f (tree k f n) (tree k f y)
```

At every admitted point f evaluates to the encoding of some Boolean b. Induction with `FlagPacket.mux_bit` identifies the value with `Policy.select` at the evaluated k and b. Its finite bound makes the expression a section of `inc (inc k)`. Thus the author proves one evaluation lemma and extracts the bit from admission. Raw simultaneous substitution commutes exactly with this tree by induction. For any admission-preserving map and any unused extra bound, `Section.observe_weaken` followed by `Section.observe_reindex` gives the original bound and element at the mapped older point. I checked both statements.

Extend the unrestricted input x by bound 2, read the new slot as f and set k to the successor of the older slot. I checked that the observed pair for every policy and bit is the size x+3 and the finite element of `FlagPacket.direct`. At x = 5 with false, the gate gives 0 and the swapped gate gives 6. Beware the first field. `GuardedChoices.run_fields` returns the **size** 8 here, while #908 returns **index** 6. Use #908's `execute_body` for the stack comparison with #902. The display experiment inlines k and makes no claim of sharing or code equality.

## What gets lost

The entire function of x and b returning the size and chosen element has no left inverse to policies. I checked this by applying any proposed inverse to the equal functions for `nested` and `gate`. Their display bodies at the successor index differ even by constructor size. Conversely, inline the constant expression zero for k and even the raw display bodies of `keep` and `zero` coincide by reduction. This last example concerns unrestricted display indices. It does not assume a native index literal zero.

Reproduce the distinction after importing `Examples.FlagPacket` with `lake env lean --stdin` in the project shell.

```lean
import Examples.FlagPacket
open SquareKit.FlagPacket
example : direct nested = direct gate := by
  funext x b
  cases b <;> rfl
example : (emit nested).quote ≠ (emit gate).quote := by decide
example : ∀ b, Policy.keep.select 0 b = Policy.zero.select 0 b := by
  intro b
  rfl
```

Keep the policy or #908 wire before specialization for exact quotation. A semantic choice can supply #902's independent input, and choosing between already typed native substitutions externally still needs *both* substitutions. `IndependentPacket.originalTyped` supplies t(e) at a successor. It provides no zero section at arbitrary k. The old `Declaration` in `SquareKit/DependentPairPresentations.lean` has no such primitive. This inspection leaves other encodings open.

## Decision boundary

Require the native extension to translate the open branch before computing it and to exhibit both computation judgments after bit substitution. Reuse `SyntaxMap.substitution` and give the rule certificates for `TheoryMap.transport` where applicable. A semantic bound proves neither. #904's administrative substitution keeps the judgment signature fixed and needs local admissibility and stable assumptions for erasure. Embedding the old derivations alone leaves reflection open.

This exposed assessment used the brief and earlier published experiments, with no peer drafts. I ran a focused Lean probe against existing imports, without a rebuild or exhaustive audit. The display comparison covers finite bounds over one natural input, with zero and mux already available. It establishes no interpretation of arbitrary native contexts or proof of conservativity.
