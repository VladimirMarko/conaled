# Which document changes can a later edit distinguish?

**Keep the author-defined language trial. Ask for a theorem about a change followed by any further change.** A rendered document can be the entire user-visible answer and still be too little information to pass from one edit to the next. The trial can test whether an author can discover, express and justify the extra information without adding a model operation to the core.

I inspected the sources at `c386cec0a66f43fcaa95d823e5df9b8d76c5b772` with the shared brief and inherited coordination messages. I saw no other assessment of this brief. The examples and proofs below are on paper. I ran no builds or trials.

## A document with a current style

A document is a finite list of marks, each plain or bold. A state is a document and a current style bit. Every such state is legal. Render the list exactly, in order, including duplicates. Do not display the current style.

* `skip` leaves the state alone. `set b` changes only the style. `stamp` appends a mark in the current style.
* `p ; q` runs p then q. `local p` runs p, keeps its resulting list and restores the incoming style. Nesting saves the style at each entry. A body has no name for the saved bit. This is a unary operation. A body allowed to refer to an earlier saved style by name would need an environment or a binder with its own lookup and substitution contract.

Use ordinary state transformers as the first interpretation. The second stores a reversed list, the style and a natural number counting stamps since an arbitrary starting count. Stamping prepends and increments. Restoring the style keeps the new count. Decode by reversing and dropping the count. Two different counts decode identically, so a left inverse of decoding on all legal representations is impossible. Encoding with zero count gives a right inverse and supplies an input for every state.

For **every** finite program p and **every** implementation state r, require

```text
decode (runImpl p r) = runSpec p (decode r).
```

Rendering follows by projection. For sequences, apply the second equation at the actual result of the first edit, including its changed count. For local, define `restore(old,new)` to replace only the style of new by that of old. Decoding commutes with restore on every pair. Apply the body equation and that fact. For stamp use reversal of a cons. The remaining leaves follow directly. No surjectivity assumption enters this induction. The right inverse matters for offering runs to all specification clients. A claim about the counter itself would require separate evidence.

Compare edits pointwise on state. Then `local p ; set b = p ; set b` follows because set overwrites the restored style. It holds even on the full implementation here. In general the decoding equation transports specification equalities only to equality after decoding. A local operation that increments the hidden count once more still simulates perfectly and violates that law on raw counts. Keep this mutation as a **passing** case for semantic preservation.

## Test the missing premise

Suppose the comparison checks only rendered outputs for every common starting state. Replacing `local p` by p always passes that check in isolation. Even the law above survives. Run

```text
local (set bold ; stamp) ; stamp
```

From empty and bold, both produce two bold marks. From empty and plain, the intended result is bold then plain. The replacement produces two bold marks. This also rules out distributing local over sequencing in general. From plain, `local (set bold) ; local stamp` prints plain while `local (set bold ; stamp)` prints bold.

There is a sharp repair for this grammar. Two states give equal renderings after every suffix iff they agree on list and style. Use skip to recover the list and stamp to recover the style by cancellation of the common prefix. Conversely equal states run identically. On representations with the proved decoding equation the same two tests characterize equality after decoding. Thus the stronger intermediate relation is forced by the chosen contexts, and retaining the count would be unnecessary. These are two **suffixes at arbitrary states**, never a finite sample of starting states. Removing stamp or hiding mark styles would require revisiting the converse.

## Which encoding pays for which guarantee?

Start with raw trees and a fold as the independent control. Keep the language equation separate from constructor equality. For an alternative, let an author supply a function choosing an element of each raw algebra with skip, set, stamp, sequence and local. For this comparison alone it suffices to prove that the two chosen elements preserve the relation on transformers given by the displayed equation. Constructor proofs compose by the preceding argument. An author can instead quantify over all relations closed under corresponding operations and instantiate with that relation.

For recovery of one tree across interpretations, test the weaker-looking demand that every operation-preserving map commute with the choice. Instantiate at the fold from raw trees to each algebra. This forces the choice everywhere to be the fold of its tree. Conversely fold commutes with every such map by induction. This is the argument in [uniform_iff](../../../../Examples/FinalPacketComparison.lean) for the [packet operations](../../../../Examples/FinalPacket.lean). It needs the tree algebra among the permitted instances in a suitable universe. Requiring the equation above as literal carrier equality in every algebra excludes the raw tree instance. Keep the law on meanings or supply a different recovery argument. A syntax quotient identifying the two sides cannot recover which side was written.

A polymorphic type alone leaves a gap in unrestricted Lean. With classical case distinction, choose stamp if the algebra equates `skip ; skip` with skip and choose skip otherwise. The raw tree gives skip, the state algebra gives stamp, and folding the former disagrees with the latter even on the empty document. This paper counterexample concerns the unrestricted type. It does not show that the expression reader can write this choice. A restricted frontend could instead supply a checked translation or a parametricity theorem. The [history closure proof](../../../../experiments/expressions/histories/extension.forms) gives induction at fixed answer parameters. Separate membership proofs at each algebra would allow the same inconsistent choice, since each branch is a generator.

## A small executable test

Lower an edit on an input variable to an open first-order term over one state base type. Use unary set and stamp primitives and binary restore on a pair. Skip returns the variable. Sequence binds the first result with let and lowers the second on the newest slot. Local pairs the original variable with the lowered body result and applies restore. No primitive accepts an edit tree. Prove by induction for every environment and chosen input slot that evaluation gives the direct transformer. Test nested local with distinct incoming and inner styles to detect saving the wrong slot.

The strongest reason to try this now is [across_iff](../../../../Applications/Stack/Comparison.lean). With identity interpretations and the graph of decode, [compatibility](../../../../SquareKit/FirstOrderComparison.lean) asks for exactly the primitive calculations above, including independently related old and new states. It yields related runs of all common open terms with arbitrary independent tails preserved. Its converse uses all terms, including a primitive on a variable. Do not infer necessity on the smaller image of edits. Pair the comparison with direct lowering correctness and stack correctness as in the [history compiler](../../../../experiments/expressions/histories/compiler/Specialize.lean). Otherwise lowering both sides with the same missing restore can pass. List operations remain host primitives.

This extends the [comparison proposal](../next.md) beyond finite tables and repeats the [history warning](../histories.md) about forgetting an intermediate result. As in the [five-point control](../../../../experiments/expressions/assignment/Direct.lean), give the reviewer an independent expected answer for all inputs. Check the selected source and emitted tree separately if claiming source fidelity. The [changed dependency](../../../../experiments/expressions/binding/many/Changed.lean) defeats both selector probes outside their family. Their bound gives no evidence about arbitrary edits.

Freeze these obligations and the generic exports before trying the withheld change. Count new host definitions, repeated constructor proofs and repairs to old clients. Prefer the function route if authors can supply the relation, scoped proof and executable connection without a second hand-maintained program. Prefer author-defined data if recovery or changing the grammar repeatedly requires host-specific bridges. The current reader's lack of general inductives matters for directly authoring the tree. It does not establish that ordinary library encodings fail. Direct Lean is the smallest control. No proposed bridge, executable or author advantage has yet been checked here.
