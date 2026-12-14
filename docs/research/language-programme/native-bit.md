# A native branch inside an old dependent projection

[Issue #909](https://github.com/VladimirMarko/conaled/issues/909) asks what
an author must supply to move [the flag experiment](flag.md) inside native
judgments. Keep the local extension when clients need to inspect derivations
or recover choices. For execution alone the existing display library suffices.
Neither result calls for a built-in notion of a bit, model or interpretation.

For example, take an input x and a bit b. Compute k = x+1, then project
the second field of the pair containing k and the following payload.

| Payload in B(k) | x = 5, false | x = 5, true |
| --- | ---: | ---: |
| choose b k 0 | 0 | 6 |
| choose b 0 k | 6 | 0 |
| choose b (choose b k 0) 0 | 0 | 6 |

The first and third agree at **every** input. Their translated projections
differ. The proof reads the tree of choices out of the actual result of
translation, before either projection or branch computation.

## Which rules an author supplies

[NativeBit](../../../Examples/NativeBit.lean) uses six additional symbols
on both sides of the projection to elimination translation. They bind
no variables. The eight rows declare a type Bit, its two literals, two
sections over k, a conditional on two independently supplied values of B(k)
and the two literal equations. The arguments to the conditional occur in
the order k, bit, high, low. The equations retain distinct high and low
variables. They are assumptions of the new theory, as are the declarations.
There is no induction principle, exhaustiveness rule or general congruence
rule for Bit here.

[Contextual](../../../SquareKit/DependentContextualAxioms.lean) takes
a table of judgments in telescopes. Each row is available directly, or
at a typed assignment in a well-formed destination. The telescope gives a
bijection between a finite list of positions and all its variables.
Each actual argument must have the substituted lookup type. This avoids
maintaining a second list of premise types or repeating the substitution
proof for each row. The table can be infinite. Its rules have finite arity.
The construction trusts the row statements. Even an inappropriate equation
would be stable under substitution. `assertionWF` and `targetWF` check the
eight new telescopes separately.

The old component of the table contains every old derivation without proof
holes, in its original object context, carried along the syntax inclusion.
This lets a new term instantiate an old proof. It retains the evidence inside
a leaf and does not reconstruct an old inference tree with new expressions
in every premise. The existing projection rules fix the original signature.
This experiment needs neither a change to those rules nor a way to instantiate
arbitrary open proof holes. A new rule with premises in different contexts
may require more than one telescope.

## What the checks show

* [NativeBitPolicy](../../../Examples/NativeBitPolicy.lean) derives typing
  and literal computation for every finite policy testing the same bit at
  an arbitrary typed index. `unused` weakens under a new type and reindexes
  by a lifted typed substitution, using formation of the reindexed type.
  `Contextual.localLaws` works for all rule applications. Reindexing an
  entire open tree additionally requires stability of its hypotheses.
* [NativeBitTranslation](../../../Examples/NativeBitTranslation.lean)
  gives a theory map on the whole extended table. The old compiler supplies
  the images of old proofs. [TemplateMap.lifted_add](../../../SquareKit/DependentTemplateExtension.lean)
  proves agreement on all old expressions. The six extra operations stay
  fixed. Closed proofs of the translated rows suffice for all their instances,
  even when the target assignment contains proof holes.
* [NativeBitPacket](../../../Examples/NativeBitPacket.lean) instantiates
  [the old projection](../../../Examples/IndependentPacket.lean) with the
  new policy. `bodyTyped` retains the type depending on the first projection.
  `bodyBeta` independently gives the equation at B(k). `openProgram` has
  the free index and bit. `noCapture` supplies the original bit under an
  unused Bit binder and then supplies the opposite bit at that binder.
  `exact_body` compares the entire translation with substitution into the
  previously emitted elimination syntax using the quoted wire policy.
  `emittedBeta` identifies the resulting leaf for either bit.
* `read_body` recovers the policy from the payload of the pack inside
  the split. `execute_readback` runs that policy on the unchanged categorical
  backend. Its two fields are x+1 and the value of the leaf selected by
  native computation. It preserves every stack tail. The earlier
  [execute_body](../../../Examples/FlagPacket.lean) compares the same
  program with supplying that value to the original machine. Readback
  ignores index and bit expressions. Execution uses the fixed x+1 and
  input bit convention. This gives no evaluator for arbitrary native terms
  and no validation of untrusted raw trees.

## What survives and what costs more

`old_only` proves recovery before adding new symbols and rows. It covers
re-presenting old derivable judgments as rows. `twice_iff` applies
[double substitution elimination](elimination.md) **inside** the enlarged
theory. Neither argument reflects arbitrary old conclusions after extension.
Such a proof must address intermediate new terms, for instance in conversion
and transitivity. The original checker and syntax, earlier clients and
backend remain unchanged. The extension uses ordinary Lean definitions
and the existing derivation datatype. No user file parser for these rules
has been built.

The [setting comparison](../../../Examples/NativeBitSetting.lean)
independently constructs a section over any display with a scalar index
and a bit of bound two. It commutes with substitution and supports the
extra binder. Its first field is the **size** k+2, so the table above uses
size 8 and index 6. The finite element agrees exactly. Even observing the
entire function of inputs cannot recover the policy (`lost`). At constant
index zero the two inlined leaf expressions themselves can coincide.

There is also a limit on possible interpretations. For B(k) = Fin k the old
operation t(m) can supply m in B(m+1), yet no section exists over all k.
`Declarations.sparse` and `missing` separate these requirements at the
level of declaration data. They do not establish soundness of all old rules
in a model. The packet family Fin (k+2) supports both sections even though
their values coincide at zero.

## Assessment and next tests

All three independent assessments used the same [brief](branch-trial/brief.md)
and had prior exposure to the example. This is separate from the
[independent author comparison](https://github.com/VladimirMarko/conaled/issues/903).

* The [author](branch-trial/author.md) checked a rule table with explicit
  premise vectors. Deriving positions from telescopes removes one source
  of duplication. The mixed application still needs a typed assignment.
  Authors still write constructor arities, slot order, substitution and
  translation equations, plus proofs connecting old declaration syntax.
* The [setting](branch-trial/setting.md) supplied a cheaper alternative
  and an important qualification. Raw display expressions sometimes retain
  branch order too. Recovering the tree from native judgment syntax and
  proving its translation justify the extension for this client.
* The [contract](branch-trial/contract.md) separated the need for new
  sections from preservation of prior proofs. The generic instance proof
  goes beyond the proposed client by handling the entire local table.
  [Branch models](branch-model.md) now show that the old projection
  theory admits a model that cannot expand, even though the packet
  model does expand.

[A reflection test](reflection.md) recovers old conclusions in a
fragment with mixed intermediate expressions and a checked obstruction
to translating the entire extension back. Before adopting the
table as an author interface, try a fresh declaration whose premises
change context and compare the remaining handwritten obligations.

Replay in the project shell with
`lake build Examples.NativeBitPacket Examples.NativeBitSetting`.
