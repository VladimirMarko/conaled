# Which proof gets shorter?

**Try uniqueness of tree folds as an optional library lemma.** Keep
`branching` for arbitrary predicates. Keep the author's `Preserves`
and `fusion` in every comparison. Induction already pays for the fork
argument once, in `semigroups/laws.forms` lines 19–28. Compare the cost of
that one proof separately from using it in five places across
`factors`, `commute`, `evaluateMirror` and `recover`.

## The shared argument

For small X and B, fix a binary g on B, r from X to B and u from
trees over X to B. If u takes forks to g and leaves to r, then
u(p) equals the fold of g and r at every p. Package u with its fork
equation, compare it with the lift on generators by
[FreeMagma.hom_ext](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Free.lean#L104-L145)
and evaluate at p. No associativity or decidable equality is needed.

For fusion choose u to be v after the first fold. The author's law at
the two folded children proves the fork equation. The leaf equation is
reflexive. This removes two induction hypotheses, chaining and binary
congruence. Comparing two arbitrary maps instead requires a second fork
proof, reflexive here. The direct Lean client already holds bundled
homomorphisms. The explicit library exports functions.

## Private checks at d3760443

I used the pinned reader on the concatenated laws, clients, variation
and finite extension. Each alternative added one import and replaced
only the fusion proof body. I inserted the adapter after the generated
Lean import and checked each project with Lean against existing builds.

| Explicit route | Fusion body bytes | All author bytes | Added Lean theorem bytes |
|---|---:|---:|---:|
| Existing induction | 595 | 17,894 | 0 |
| Two preserving maps | 329 | 17,642 | 461 |
| One map against a fold | 214 | 17,530 | 399 |

Counts include whitespace and exclude Lean namespace and inspection
commands. Neither change saves a single argument in `recover`. Test
optional reconstruction there independently, keeping the two fusion
applications, orientation, middle test and reflection at the left word.

**Hypothesis control.** I checked `recover` on `left` and `right`
with words embedded by `some`. Concatenate present words, set
`none * b = b` and `some a * none = none`. For a present singleton t,
`(t * none) * t` gives t and `t * (none * t)` doubles it.
Requiring a semigroup here would exclude this valid client. The
associativity proof still belongs in `factors` for word evaluation.

**Choice control.** I changed only the generated reflexivity argument
in `assocExample` from `normal left` to `normal right`. Lean accepted
it and printed the changed reference. Compare resolved occurrences
against the authorized expansion as in #1021. A #1024 receipt for
another input gives no evidence for this choice.

I saw the brief and coordination history, with no prior authorship
of these clients. These were exploratory checks without an independent
audit, held-out trial or timing comparison.
