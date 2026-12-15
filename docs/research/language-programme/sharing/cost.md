# Cost assessment for #1042

**Retain the pure source-let route and its pruned version for the trial.** They use ordinary compilation, preserve arbitrary tails and attain sharp primitive counts on the duplicate and nested controls. Keep the existing direct client. A cheaper instruction sequence is a separate goal.

## Cross-check

At 8b0c6150, I transcribed the straight-line operations in FirstOrder.compile, Applications/Stack/Machine.lean and the provisional Emit.loop into [an independent Python counter](work/cost/count.py). It counts every left-spine cons visited by Program.append and runs the resulting instructions with a saved sentinel and input lengths 2 and 3. Both versions agreed on lengths for k = 0 through 4. These are independent model calculations, without executing Lean or measuring physical allocation. No other assessments consulted.

| Program | k | Direct → shared calls | Instructions | Program.append visits |
|---|---:|---:|---:|---:|
| Duplicate | 1 | 3 → 2 | 32 → 36 | 151 → 174 |
| Duplicate | 2 | 7 → 3 | 72 → 53 | 511 → 358 |
| Nested | 1 | 13 → 5 | 132 → 83 | 1231 → 573 |
| Nested | 2 | 73 → 10 | 732 → 173 | 12271 → 1762 |

* Price.steps_let and twice_steps give 7 and 17 overhead, respectively. Duplicate takes 19 + 17k instructions versus 10·2^(k+1) − 8 direct. For nested, the older slot costs two projections and the weakened first input three. Inner body and seed cost 11 and 12, giving 29 + k(36 + 18k) overall. To test structural optimality, compile the duplicate alone with firstArg then k+1 repetitions of Certified.dup and primitive, costing 4 + 2k.
* Charging append traversal as defined, pair(F,G) adds |F| + 3|G| + 10 visits beyond children, where bars count instructions. Binding P adds 4|P| + 17. Duplicate has 58 + 116k + 34k(k−1) visits and peak k+1 extra stack cells. Even with a single source body, the compiler traverses each occurrence. A continuation builder could remove repeated append traversal. Ordinary word append (Examples/WordLibrary.lean) separately traverses left lists costing |x|(2^(k+1) − 1) on shared duplicate. Nonempty results still grow exponentially.
* Dispatch.lean ends in an eager #eval of direct dispatch. Separate reusable count proofs from that probe for a fresh large-k replay. ReadPlan.program unfolds each named reference independently. Repeated named doubling can inflate the selected tree before sharing. Measure source bytes, selected nodes, leaves, quotation, emission, compilation and proof checking separately. Include a nested seed under a discarded binder and count actual seed visits. Emit delays the seed but supplies the body eagerly even for k = 0. Term.restrict and rename may traverse replicated syntax. A slot in an untaken branch would defeat syntactic demand prediction. Compare Flow.size and Flow.execute on both routes if adding branches. The current pure contract permits skipping and reordering, while effect traces would need a separate proof.

## Bounds and acceptance

Depth.required needs only tick agreement on zeros, and Attain.attained meets it. The same rank argument gives k+1 on duplicate. Transfer to every compiled tail via Traversal.calls_compile. To cover arbitrary straight-line binary stack code directly, bound the maximum rank across register and saved stack by initial maximum plus calls and choose the all-zero tail for each shape. No such extension was checked here. For actual dispatch on arbitrary carriers, generalize Traversal.dispatch_eq beyond Nat and pair with runMeasured_cost. Compare installed listings and runs on the four rows above, including unequal words and nonempty tails. Keep k = 0 as a family control only.

**Associativity changes the bound.** On paper let T start as (xy)(xy). Each outer step produces (Tx)(Tx) followed by k copies of T. For positive k build the latter by squaring with lets in O(log(k+1)) calls per step, preserving order. Conversely unit-length inputs yield L₀ = 4 and Lᵢ₊₁ = (k+2)Lᵢ + 2. With m binary appends, maximum length is at most 2^m by induction, even with lets. This gives Ω(k log(k+2)) for append and a matching asymptotic upper bound for all associative operations. The quadratic tick obstruction requires a nonassociative interpretation. These bounds concern binary calls only.
