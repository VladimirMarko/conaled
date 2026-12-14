# Reflection for #1003

**Keep the checked constructors and decide separation on the source
telescope.** At `185462c7`, the strongest reason is
`Examples/NativeBitQueries.lean` (`check`, `exact_check`, `iff`).
Equality of words, membership and equality of payloads at a requested
index already decide derivability on both sides of the extension.
`NativeBitActions.lean` proves the separation argument for name maps.
Reuse it there. For terms, keep the exact substituted form and derive
forward preservation by `specialize`. No restriction of test colors is
needed.

## Finite criterion (paper argument)

Take a finite telescope built by `root` and `Key.fiber`, with decidable
source and destination name equality. Every root supports every finite
word of outer `s,d` operations. A payload variable has a fixed normal
fiber, including when introduced over a projection. Assume a checked
action that replaces each root by its image word, each payload variable
by its image origin in the substituted fiber, and carries chosen values
to chosen values.

1. For every pair of distinct roots, neither image word may occur as a
   subterm of the other, including equality. Compare each image against
   the successive inner words of the other. For example, `x ↦ d z` and
   `y ↦ s(d z)` change `s x = y` from false to true. Conversely cancel
   matching outer constructors in any image equality until one original
   word reaches its root. The two root images are then comparable.
   For the same root a strict self-containment is impossible by size.
   Images `s z` and `d z` therefore pass even with a shared leaf.
2. Within each **source** normal fiber containing variables, compare
   their image origins pairwise for distinctness. Include one extra
   origin `none`, mapped to `none`, precisely for a fiber `s w`.
   Its witness is `Item.chosen w`. Any collision gives a failing
   `Query.same` at the first item's key that becomes true. Fibers
   without variables have at most one origin.

These checks suffice because word reflection restores both membership
tests in `same` before the second check is used. Each failure constructs
a counterexample. No bound on source word depth is needed.

## Which witnesses exist?

An arbitrary `Frame` supplies no such finite inventory. For generated
requests, prove coverage by construction. Even for arbitrary checked
records over the generated telescope, the following stronger argument
looks available. Use `prior_valid` on `Key.law` at the all-true coloring
and compare with `Key.value`. Cancel the injective numeric constructors
to get leaf value 1. Every payload has value at least 3 there.
Likewise `Item.law` and `value` exclude a root as a named origin.
For payload names, division by two at every coloring and `distinguish`
identify their recorded fiber. For `none` at a non-successor word of
code k, the fallback in `NativeBitItems.normal` would force k = 2k+1
by `eval_t`. See `NativeBitColors.two` and `NativeBitLimits.digits`.
This argument concerns the support of normal forms only.

## Decisive controls and limits

Send `x ↦ s z`, `p : B x ↦ t z`. This passes both checks, although
z colored true yields 3, inaccessible at a binary root. Factor through
a fresh `v : B(s z)`. The second map `v ↦ t z` destroys rejection of
`v = t z`, yet the composite still passes. Recheck the composite when
a factor fails.

An independent Python comparison of normal forms tested 903 assignments
for roots x,y, payloads p,q over x and r over s y. Root images used
one leaf z with up to two constructors, with two available variable
origins per fiber plus each legal declaration. Directly comparing all
three query kinds through source depth two agreed in every case. Of 176
passing assignments, 44 sent p to the declaration. This bounded check
omits typing and raw syntax. The proposed proofs have not been checked
in Lean. I inspected the pinned sources and shared brief independently
without reading other assessments or participating in the proposal.
