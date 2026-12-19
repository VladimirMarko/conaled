# Restoring a unit and an involution together

[#1112](https://github.com/VladimirMarko/conaled/issues/1112) tests the
[restoration argument](README.md) with both [unit laws](../rules.md).
Replay in the development shell with
`bash experiments/expressions/restore/replay.sh`.
The script emits ordinary source, checks explicit arguments, compares 261
entries with the independent reader and compiles the Lean bridge and tests.

## Neither order works unchanged

Write e for the point, T for the tag and f for the binary operation.
Assume f(e,x) = x = f(x,e) and T(T x) = x. The seed s is arbitrary.
The body b is any endomorphism of the underlying set, including constant
functions and closures over outer variables. It need preserve no operation.

* Apply the option construction last. The new point is fresh and the
  operation has both unit laws. Tagging always returns an old value, so
  even two tags on the fresh point cannot return it.
* Apply the flag construction last. Two flips cancel. Multiplication
  returns a plain value, so multiplying the point by a marked seed cannot
  return the marked seed.

These are the actual operations from #1065 and #1078. The proofs
`unit_last` and `flag_last` in [Combined.lean](../../../../experiments/expressions/restore/Combined.lean)
work for arbitrary inputs, including the output of the other extension.
The failures concern equality in the extended carrier. Agreement after
decoding cannot establish admission there.

## Reuse the maps, repair the product

[Ordinary source](../../../../experiments/expressions/restore/both.forms)
keeps a flag over an optional value. Flip the flag for T. The point is
plain fresh. Start the seed plain old. Inspect by lowering the flag with
the option tag. Only plain fresh inspects as fresh. Marked fresh gives
old T(e). Decode by restoring the resulting option.

If one input inspects as fresh, return the other input intact. Otherwise
multiply the two inspected old values and inject the answer plain old.
This change preserves a pending mark in either unit case. The body always
decodes, applies b and injects plain old. Retaining a mark through b would
silently require an extra equation on arbitrary closures.

For two extensions with decoders r and q, a raw map k lifted first to m
and then to n gives the composite square by substitution. From
k ∘ r = r′ ∘ m and m ∘ q = q′ ∘ n obtain
k ∘ r ∘ q = r′ ∘ q′ ∘ n. To reuse request preservation one also needs
both equations in the final carrier, preservation of every final operation
and seed by n, and preservation by the composite decoder on lawful originals.
Individual preserving decoders on the intermediate models would suffice
when their laws hold. Here the intermediate option tag fails involution.

* `lift` proves the option square, uses the existing `crosses` and
  `liftOps` proofs for flags, checks the changed product and lifted body,
  then invokes the shared `through` proof. This yields unrestricted
  preservation on arbitrary original models.
* `drop` proves agreement directly. The two exceptional product branches
  use the two unit laws. Turning a marked value uses involution on its
  restored value. The body equation holds for every slot value.
* `runs` installs the selected term using `exact_install` and the ordinary
  compiler for any scoped term, pair of free variables and typed saved tail.
  These arguments need no choice of normal form for arbitrary equations.

## What an author writes

Both clients require a preserved request or a checked direct representative
and agreement. Either way the author still chooses the laws. Here are
physical lines in the two additions, including line breaks inside proofs.
The shared baseline is the previous replay. Counts exclude imports,
blank separators between client declarations, tests and documentation.

| Request | Request source | Direct recipe and fit | Preservation for recovery |
| --- | ---: | ---: | ---: |
| b(f(e,T(T s))) | 4 | 1 + 6 source | 18 source + 1 Lean |
| b(f(T e,f(T(T s),e))) | 4 | 4 source + 5 Lean | 7 Lean |

The shared source setup includes four lines for both rules and the
request type, 18 for the layer and tag proof, and nine for double-tag
transport and the point-map premise. The latter premise takes three
Lean lines to discharge with empty-index elimination. The data eliminators
`noCases` and `noneSmall` used here do not accept a proposition-valued
family. This is a boundary of this spelling. The second client uses Lean
rewriting throughout its proofs. Its direct fit also needs equality of
two empty tuples by function extensionality. The recovery-specific Lean
setup from `unit_law` through `runs` spans 98 lines including separators.
For these clients the direct proofs are cheaper. The longer setup accepts
new preserved requests without requiring their authors to invent recipes.

`first_syntax` and `second_syntax` check literal recovered trees against
the direct recipes. They select b(s) and b(f(T e,s)) respectively. Both
proofs are by reduction. The installation theorem separately establishes
semantic agreement. Neither client needs a search at execution time.

## An extra interaction law changes the answer

If T fixes e, the second answer also reduces to b(s). The combined
extension moves the point (`tag_moves_point`), even when the original tag
fixes it. A request requiring that additional law cannot simply be run
there. For the original two laws it would be unsound to discard T e.
Use list append, with T exchanging the empty word and the one-letter
red word and fixing everything else. At the empty seed and identity body
the second result is red and the first is empty. Under two nested binders
`under_binder` executes the second selection and returns red followed by y,
then red followed by x, preserving every saved value. Taking x empty and
y a single blue letter distinguishes swapping the captures.
