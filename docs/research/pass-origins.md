# Which input did the optimizer use?

Tag each free occurrence in the source with its own label. This is the
[exact presentation](../../Applications/Containers/Completion.lean).
Carry a tag to every copy when inlining. For sharing, first decide
which tags can be identified. The choice determines which questions
remain answerable.

## A relation on addresses

For a [pass](../../Applications/AD/PassOrigins.lean) from t to u with
label map a, relate old address p to new address q exactly when
`a (ports t[p]) = ports u[q]`. A label may have zero representatives.
The invariant compares the old consumer at inputs pulled back along a
with the new consumer, for **every** assignment of new labels.
Composition composes label maps. Recompute the relation from these
labels, since a relational join through an empty intermediate group can
lose a pair. A later pass can merge groups. It cannot use the composed
proof to split them again.

With labels unchanged, `criterion` characterizes equality of all grouped
slopes at one assignment by equality of the two derivative maps there.
The global invariant implies this test at every assignment. In particular
`inline` and `share` use the same beta law in opposite directions.
`nested` permits independent rewrites in the body and in every replacement.

There is a stronger observation when a replacement stays fixed.
For original tag i and address j inside its replacement, select every
outer occurrence tagged i. Invert the substitution address equivalence
on each pair (outer occurrence, j). Sum the resulting slopes.
`through_eq` factors that sum into the grouped outer slope at the
replacement values times the independent inner slope at j.
Thus `copies` preserves this sum even when the outer rewrite duplicates
or discards occurrences. Distinct inner addresses remain distinct
even if they carry equal names. For a rewrite of the replacement itself,
use its own surviving labels and the grouped result of `nested`.

## What can fail?

[The examples](../../Examples/PassOrigins.lean) label the two factors
in a let-bound square separately. The original ports are A,B. Inlining
gives A,B,A,B. Each pair of copies contributes twice the other factor.
A nested let captures the earlier binding while reading one additional
free input. In the unused binding case an entire group vanishes and its
old sum is zero. This says nothing about strict evaluation of its
definition or how often a machine loads it.

At y = −1, x*y+x and x+y*x both have total x slope zero. Keeping the
three tags in positional order would change the first contribution
from −1 to 1. The checked reversal of tags 0 and 2 supplies a valid
transport. Shared equality alone cannot choose that reversal. Reject
a request for the old first contribution without such evidence.

## A two-input stack trial

The client writes both [arithmetic](../../SquareKit/Arithmetic.lean)
terms explicitly and checks their real meanings against the labelled
terms for arbitrary assignments. It runs the integer tangent handler
from [the scaled compiler](scaled-compiler.md) with a unit seed at
the requested factor. At (3,3) each program returns value 18 and
contribution 6. The general integer result and the grouped real
calculation agree by the displayed doubling formulas.

| Observation | Retain the let | Inline both copies |
| --- | ---: | ---: |
| Tag entries in the free occurrence list | 2 | 4 |
| Multiplications in the forward expression before differentiation | 1 | 2 |
| Emitted instructions stored | 29 | 32 |
| Instructions for one tag query | 29 | 32 |
| Instructions for both by separate runs | 58 | 64 |

Preparation here means assigning a Boolean projection to each free
read when writing the two terms. One tag per read is sufficient, and
the compiled input projections already encode them. There is no side
table or search. A query prepares two scalar seeds and executes the
whole program. These counts exclude proof checking, selection time
and the arithmetic inside a primitive. They measure neither heap
bytes nor unique ownership. Retaining the let wins on this example.
Keeping only the inlined program still answers the two grouped queries
without storing the old program. With value alone requested one can
tie both inputs, erase the tangent payload and discard provenance.
The trial gives no automatic transformation of arbitrary stack code
or preservation of its demand, layout or allocation behavior.
