# Author trial with two runtime inputs

For [#902](https://github.com/VladimirMarko/conaled/issues/902), keep the
categorical compiler and pass the selected component as a second input.
The same compiled program returns 0, 6 and 7 at index 6. Its input carries
the choice. This tests preserving a selection made by the caller. Computing
a choice inside the object language from a flag is a separate experiment.

## What the author had to change

The [original constructor](../../../Examples/LanguagePacket.lean) binds a
successor and uses it twice. The [bounded proof grammar](../../../Examples/DependentPairSharedFragment.lean)
has only one index premise for pairing. Changing just the arithmetic at
that premise leaves the two components tied. I left that client, its
bridge and the command grammar intact and wrote one additional Lean client.

* Direct Lean takes `a : Nat` and `b : Fin (a + 2)` and returns
  `project ⟨a, b⟩`. The bound lives in the input type. Packing the index
  back with the projected value preserves the fiber for observation.
* Native typing needed most of the setup. I reused
  [Γny and contextNY](../../../Examples/DependentPairTypedClient.lean)
  for `i : N, j : B(i)`, proved the family and variable premises, then
  applied the pair and second rules. The type of `snd (pair i j)` uses
  `B(fst (pair i j))`. The separate native second beta derivation identifies
  the result with `j` at `B(i)`. Adapting the
  [computed client](../../../Examples/DependentPairComputedTyping.lean)
  required restating family formation over the larger context and assembling
  the numbered premises by hand.
* I added a tiny local tree with `packInputs` and `split`. Its two
  interpretations quote elimination syntax and produce FirstOrder terms.
  For the single tree `split packInputs`, `exact_quote` uses the existing
  projection translation laws for second, pair and variables. Rewriting by
  that equation gives the [native compiler](../../../SquareKit/DependentPairTheoryMap.lean)
  derivation at exactly the quoted term, mapped context and mapped motive.
* Ordinary [FirstOrder](../../../FirstOrder.lean) needs only
  `.pair (.var (.there .here)) (.var .here)` in a two-slot context.
  The split keeps both fields. The input is `(((), a), b.val)`. Evaluation
  agrees with the fields of the direct result by reduction. Variable lookup
  uses projections and composition, and pairing combines the results.
  No new primitive, instruction, target law or checker rule was needed.

## Checked observations

The [stack theorem](../../../Applications/Stack/Machine.lean)
`compile_correct` and that evaluation equation give `run` for every
`a`, every `b : Fin (a + 2)`, every tail shape and every tail value.
The empty-tail specialization uses the frozen `recover_fields` to recover
the exact dependent result. At 6 the [original client's](../../../Examples/DependentPairSharedClient.lean)
`wrongAnswer` is correct on input 0 and `answer` is correct on input 6.
Input 7 exercises the upper valid endpoint. Raw input 8 reduces to
recovery failure. These examples use one program with runtime data.

A competing FirstOrder term reads the older slot twice. On input (6,0)
its second field is 6. Both outcomes satisfy the bound. `copy_fails`
refutes universal evaluation correctness and `copy_stack_fails` uses the
compiler theorem at the empty tail to refute universal stack correctness.
The checker still accepts the well-typed copying term. The failed contract
is preservation of the chosen value.

## Evidence and limits

I ran `direnv exec . lake env lean -EhasSorry` on the isolated trial
against the built imports at [149ef7f5](https://github.com/VladimirMarko/conaled/tree/149ef7f56b52eacda678efcc7526f7132eac154c)
with Lean 4.35.0 and default elaboration budgets. The native and quotation
probe passed. I indexed the tree by tag to exclude repeated splits. The
first execution proof then left a reflexive equality after rewriting.
An explicit `rfl` closed it and the full focused check passed. These were
Lean proofs about instruction execution. I performed no separate runtime
benchmark, full build or exhaustive audit. I had the brief, issue, existing
clients, prior programme discussion and inherited coordination context.
I did not read the other assessments for this trial. Model configuration
and a separate trial time budget were unavailable. This is one author
attempt and supplies no evidence of model diversity.

The source beta proof and the direct semantics both select the second
variable. Their connection is explicit for this fixed expression through
the chosen input interpretation, quotation and field equation. I did
not prove soundness for arbitrary native proofs, extend the old resolver,
or derive the new tree by translating the original bounded grammar.
Before generalizing, try a second native expression using this enlarged
context. Track repeated formation and premise assembly separately from
the work of implementing the new expression. To test conditional
computation, supply only an index and a flag, prohibit a precomputed
payload and require the same all-tail result for both branches.
