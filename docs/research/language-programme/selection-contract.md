# What would rule out copying the packet index?

**Keep the checker, packet representation and stack compiler.** For
[#902](https://github.com/VladimirMarko/conaled/issues/902), try one open
program in the context `n : N, y : B n`. Run it twice with the same index
and different values of `y`. The author supplies the choice as data. This
tests preservation of a runtime input. Computing a choice from a flag
inside the object language would be a further experiment.

## Where the old test loses its power

In [computed typing](../../../Examples/DependentPairComputedTyping.lean),
`pairRaw e` pairs `s e` with `t e`. The
[declaration](../../../SquareKit/DependentPairDeclarations.lean) gives
`t e` type `B (s e)`. The [chosen interpretation](../../../Examples/DependentPairTheoryModels.lean)
gives it numeric value `s e`. Typing alone leaves that value open.
The [fragment model](../../../Examples/DependentPairSharedModel.lean)
fixes it again in `selected`. Consequently every expected packet lies on
the diagonal. [LanguagePacket.construct](../../../Examples/LanguagePacket.lean)
is correct to duplicate the successor. Even a projection that silently
rebuilt the payload from the first field could pass all the original
end-to-end examples. The separate `split_project` law covers arbitrary
packets and would expose such a change to `split`.

The [existing code grammar](../../../Examples/DependentPairSharedCode.lean)
has one variable slot and each packet constructor takes only index code.
Its [quotation](../../../Examples/DependentPairSharedQuotation.lean)
always supplies the corresponding `t`. The original
[compiled_image](../../../Examples/DependentPairSharedClient.lean) therefore
cannot certify a new free payload by specialization. This is a limit of
the bounded source image.

## Evidence for the new program

1. Use the actual projection rules with empty proof hypotheses. The
   [typed client](../../../Examples/DependentPairTypedClient.lean) already
   has context `Γny`. Its longer context illustrates the pattern in
   `selectedClient`, which itself returns `z`. For the shorter context
   derive the pair `p = pair N familyB n y`, then derive `snd p` at
   `familyB` instantiated at `fst p`. The second beta rule identifies
   `snd p` with `y` at `B n` on the constructor. Keep the dependent
   projection type visible through native compilation.
2. Apply `DependentPairJudgments.compile` to that derivation. Compare the
   emitted code's quotation with the raw term of the mapped judgment,
   including the pack, second elimination and its motive. Follow the
   [native comparison](../../../Examples/DependentPairSharedTyping.lean).
   Quoting just `y` would preserve the beta result while failing this
   syntax test. Use the same code for quotation and lowering. An unused
   quotation paired with a separately written evaluator leaves their
   connection open. The syntax comparison belongs before stack lowering.
3. Specify the direct result independently as `⟨n,y⟩` for every natural
   `n` and every `y : Fin (n+2)`. The first field records the dependency
   of the observed component. With input `(((), n), y.val)`, ordinary
   [FirstOrder](../../../FirstOrder.lean) can pair the older variable
   with the newest. Variable lookup and pairing give `(n, y.val)` by
   evaluation. Prove that equation for the actual lowering. Then apply
   [compile_correct](../../../Applications/Stack/Machine.lean) for every
   stack shape and tail, yielding exactly `((n, y.val), tail)`.
   `compileSquare` forgets the tail. Apply `recover_fields` to recover the
   selected packet. These steps require no extra primitive or target law.

## Controls and limits

Fix the code before quantifying over environments. At index 6 the old
`wrongAnswer` becomes the right answer for input 0. The old `answer` is
right for input 6. Both pass recovery, so checking successful decoding or
the index would miss the error. Any deterministic result depending only
on 6 would have to equal both packets, contradicting `wrong_selection`.
In particular, running a term that pairs the older variable with itself
must disagree at input 0. A variant that always returns zero fails at 6.
The universal statement also covers 7 in `Fin 8`, which distinguishes
a free input from a two-way selector. Raw input 8 falls outside this
environment contract. Rejection by the output decoder alone establishes
no input validation.

This is a source inspection and paper argument at
[149ef7f5](https://github.com/VladimirMarko/conaled/tree/149ef7f56b52eacda678efcc7526f7132eac154c).
I saw the shared brief, issue and prior programme conclusions. I had no
prior role in this experiment and saw no parallel drafts. Separate assessments
do not establish model diversity. I ran no Lean
probe. The proposed links remain to be checked together. The argument
concerns this open judgment and leaves general interpretation of target
proofs, author effort and changes to the command language untested.
