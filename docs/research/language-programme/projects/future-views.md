# Finite agreement can suffice without a local countermodel

A reviewer asks whether every universally invalid identity has a particular
finite refutation. On the [four-letter fork](../positive.md#two-ways-a-pair-can-merge)
there are two different answers to two related requests.

* Given agreement across **every future** finite assignment, conclude validity.
  [`complete`](../../../../experiments/expressions/branching/JointViews.lean)
  proves this for every pair of binary trees at every stage.
* Given the persistent failure of validity, produce **one current** finite
  refutation. [`no_extraction`](../../../../experiments/expressions/branching/ForkLogic.lean)
  refutes this implication at the root, for the two products l·r and l′·r′.

Both use the same finite models. A witness includes a semigroup, a covering
list, internally decidable equality and an assignment to the whole alphabet.
The products must remain distinct. The difference is when the assignment
must be available.

## The three stages

The root has four letters in two groups. In one terminal stage l and l′
merge. In the other r and r′ merge. Each terminal alphabet has three
letters. The two words [l,r] and [l′,r′] stay different through both changes.

| At the root | Result | Why |
| --- | --- | --- |
| Observe any persistently unequal letters with a Boolean function | Yes | Use the group bit at the root. At a tip use the current view. |
| Split the negative inequality of the words into head or tail inequality | No | Each candidate distinction disappears at one tip. |
| Refute validity | Yes | The free semigroup distinguishes these words even after either identification. |
| Give a finite countermodel | No | Each identification forces equality of its assigned pair at the root. |
| Assert that there can be no finite countermodel | No | Both tips have witnesses. At every stage the double negation holds. |
| Give a finite countermodel for l·r versus r·l | Yes | Reading the group bit distinguishes the first position. |

The fourth row concerns current witnesses only. The fifth explains why
agreement of all such current folds is too weak as a premise for the first
request. At either tip a Boolean test of the second bit of the remaining
view suffices. More generally, if two words agree under every finite
assignment at that tip, the finite factor construction forces their views
to agree. The two views together determine every letter, hence each list.
Every local tree has a representative on the four letters. That proves
completeness without choosing the location of a persistent difference.

## What is interpreted?

Use presheaves on the opposite of the extension order. The arrows of the
diagram go from earlier to later. A predicate is a subfunctor. The bottom
Grothendieck topology requires no additional gluing. In the following
clauses the context travels along the indicated arrow.

* Equality compares elements in the current fibre. Conjunction and
  disjunction are local. Implication tests every future arrow. Negation
  therefore excludes a witness now and at every later stage.
* Existential quantification takes the image of a projection. A universal
  tests all elements over every future. The [internal comparisons](../../../../experiments/expressions/branching/ForkLogic.lean)
  use the library's sheaf image, universal quantifier, implication, join
  and equality predicates. In particular the universal over model codes
  is checked against the direct clause for validity on this pair.
* A function is a section of Mathlib's `functorHom`. It acts on every
  future fibre and commutes with later transitions. [`observable`](../../../../experiments/expressions/branching/ForkLogic.lean)
  includes the inequality predicate in the image obtained by forgetting
  such a distinguishing function. No simultaneous selection is required.
* Lists use the existing initial list algebra, with entrywise transport.
  Trees use `FreeMagma.map`. Folding commutes with transport by agreement
  on generators. The free semigroup family gives a local test for validity
  without requiring that family to be finite or decidable.

[Model codes](../../../../experiments/expressions/branching/ConeModels.lean)
are one universe larger than the small carriers. Over a context Γ,
a code gives a diagram of semigroups on its category of elements and a
natural transformation from the alphabet pulled back there to the
underlying diagram. The [representable construction](../../../../SquareKit/Internal/RepresentableClassification.lean)
restricts both along a substitution. At a stage the context is representable,
so the elements index its future arrows. A witness at a tip need not extend
to an assignment at the root.

A covering list at a stage must still cover all elements after each
transition. That makes the transitions surjective. A decision on two
elements gives equality here or inequality through all future arrows.
This makes the transitions injective. Together they give bijections.
The proof reducing a witness to a respecting assignment uses just
reflection of equality and the current cover. Conversely, any respecting
finite assignment gives a constant diagram on the cone. [`local_iff` and
`detect_iff`](../../../../experiments/expressions/branching/LetterTests.lean)
turn this into an exact test with Boolean observations for arbitrary
representative trees.

Try replacing internal decision by ordinary equality tests in each fibre.
The [rectangular band](../../../../experiments/expressions/branching/MergingBand.lean)
stores pairs of letters and multiplies (a,b) by (c,d) to get (a,d).
Assign x to (x,x). The 16 pairs at the root cover both future fibres,
which each have nine pairs. Each fibre has a decision procedure, and the
two products stay distinct. Nevertheless a transition merges distinct
pairs. This is an invalid witness for the specified request.

## Limits and reuse

The [direct calculation](../../../../experiments/expressions/finite/Fork.lean)
uses just the two continuations and a reflection premise. It remains the
smaller way to check a proposed observation. The categorical version pays
for explicit contexts, quantifiers and transport once. On a new word
pair an author can use the same local test and factor construction, as
the reversed-order control does. Changing the alphabet would require a new
description of its views. Changing the site could invalidate joint
detection. Support for library-defined families, substitution and
evaluation laws would let authors move this reasoning between projects
without rebuilding the underlying logic.

The metatheory here permits classical choice, including when obtaining
a Lean equality procedure for the current fibre in `local_iff`. The direct
proof `Cut.Fork.no_counter` has no axiom dependencies. Its companion
`observed` uses propositional extensionality. Classical reasoning about
this diagram supplies no internal decision of the alphabet. These are
semantic calculations. To infer nonderivability in a particular source
theory one would additionally need a sound interpretation of its rules,
including the universe of quantified algebras, list and tree eliminators,
and a translation preserving the proposed judgment and hypotheses.

## Replay

Run `bash experiments/expressions/finite/replay.sh` in the repository
environment. With `finite` set to its printed evidence directory, run
`bash experiments/expressions/branching/replay.sh "$finite"`.
The [script](../../../../experiments/expressions/branching/replay.sh)
compiles five additional modules and prints the two axiom comparisons.
