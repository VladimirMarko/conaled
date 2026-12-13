# Can two authors extend the same running example independently?

Keep the named program and ordered substitutions as the first executable
example. Before choosing a common kernel, ask one author to change how
variables bind and another to change which value a packet carries. Give
each the original language and a frozen extension interface. Combine their
work for the first time during evaluation.

## Why vary the selected value?

At [3ed4e983](https://github.com/VladimirMarko/conaled/tree/3ed4e983a201d67075b5c2bd2e1cdbcd2e42f05f),
[compiled_image](../../../Examples/DependentPairSharedClient.lean) ties
native derivation compilation, exact target quotation and execution together
for every source proof in the fragment and every environment. Keep all three
checks. The negative test already rejects zero in the right fiber.

But [makePacket](../../../Examples/DependentPairSharedCode.lean) computes
both numbers as `n + 1`. A backend that reconstructs the selection by
copying the index meets that particular value specification. Even exhaustive
testing of those constructor outputs cannot distinguish copying from
retaining the selection. The [five rules](../../../Examples/DependentPairSharedFragment.lean)
give authors one packet constructor and a single variable sort with one
variable. This leaves two different design questions open.

## Can binding disappear from the author's proof?

Compare explicit scoped substitution with a contextual logical framework.
[Cave and Pientka](https://www.cs.mcgill.ca/~bpientka/papers/lfmtp13.pdf)
make substitutions between contexts first-class. In
[Beluga](https://www.cs.mcgill.ca/~complogic/beluga/manual/), an open LF
object carries its context, and programs can quantify over contexts and
substitutions. Try representing a binding rule by LF abstraction and
instantiating its body with a typed simultaneous substitution.

Have the first author add `let` for natural indices with a packet-valued
body. Require substitution through the binder for arbitrary well-typed
environments. In `let y = double x in packet (succ x)`, substitute free
`y` for `x`. With free `y = 2`, the packet index must be 4. Capture gives
6. Check the resolved tree independently, including the unused binder.
Measure which lifting lemmas disappear and which return when reconstructing
the source derivation and target quotation in Lean. LF substitution alone
cannot certify the name resolver.

## Can preservation survive an unknown extension?

[Michaelson, Nadathur and Van Wyk](https://arxiv.org/pdf/2312.14374)
distribute proofs across independently specified language modules. Their
rule discipline restricts extensions of a host relation to conclusions
whose designated primary argument matches a constructor the extension
introduces. They also restrict proof case analysis on extensible relations.
[Extensibella](https://mmel.cs.umn.edu/) composes modular proof fragments.
Compare this discipline with extending the closed grammar and revisiting
its induction proofs.

Have the second author add `lastPacket n`, retaining index `k = n + 1`
and choosing `k + 1` in `Fin (k + 2)`. Substitute this constructor into
the first author's example. Require results (4,4) and (4,5) for the two
constructors. Compile both coordinates through [FirstOrder](../../../FirstOrder.lean)
using a natural-number function target with successor and doubling. The
additive target rules out successor by `eval_addMeaning_zero`. Prove the
bound and recover the selected
packet for every environment. Demand an independently replayable combined
preservation proof under the existing Lean audit. Record any new mixed
case, checker edit or extra assumption. A rule changing the old constructor
itself should expose the restriction on extension.

Compare setup, repeated author proofs and integration repairs separately.
Retain the direct client throughout. These are proposed trials from source
inspection and primary literature. I saw the brief and existing recommendations,
read no sibling reports and ran no compiler or author trial. Neither approach
has demonstrated this combined dependent contract here.
