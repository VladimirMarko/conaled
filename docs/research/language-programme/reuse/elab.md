# Elaboration and proof choice

Try optional reconstruction on both mathematical routes. Keep the author’s
statement, rule, direction, operation, map and proof references explicit.
The strongest case is `recover` in `finite/finite.forms` lines 17–33.
Its two fusion calls use the same preservation witness at different trees.
In a private Lean probe I replaced the first six arguments of each fusion,
the first four of both chains and the first three of symmetry by holes.
All 23 filled. With the original laws, clients and finite extension through
`recover`, the #1021 driver passed every declaration comparison against the
original explicit file, then rejected the unsupported execution pattern.
No associativity, finiteness or decision instance was added to this lemma.

## How far holes go

I concatenated `semigroups/{laws,clients,variation}.forms` then
`finite/finite.forms` under `experiments/expressions`. I inserted Lean
`_` in the output of `scripts/forms.py`, keeping statements fixed.

* Omitting carriers and endpoints in 14 chains, eight symmetries and four
  congruences (97 argument positions) compiled. The original structural
  check first disagreed at `fusion`. The inferred left endpoint folds a
  fork where the author applies the operation to two folds. The printed
  congruence even mentions `FreeMagma.liftAux`.
* Also omitting the first six parameters of all five fusion applications
  failed at `evaluateMirror`. Lean could not match `flippedFork` against
  preservation with unknown operations and map. Keeping those three and
  omitting only the first three types at each fusion compiled.
* Even fully explicit output first disagreed at `reverseWord`. Printing
  the installed definition with proofs showed a generated auxiliary
  theorem where the source applies `dual`. Its body contains that
  application. Test the unassisted baseline before attributing a
  discrepancy to inference.

For an intentional fault, change just `normal Letter left` to
`normal Letter right` inside the reflexive witness of `assocExample`
(`clients.forms` line 9). Keep its statement and embedded source bytes.
Lean accepted it. The original reading rejected at `assocExample`.
The same normal word makes either endpoint usable. Keep that occurrence
explicit or specify which side supplies it. Also retain the existing
`u` versus `outer` control where a same-typed substitution changes the word.

## Boundary to test

Prefer a deterministic expansion to ordinary forms for a small set of
omissions. For instance take the outer endpoints from the two named
equalities and the middle from the first proof’s right side. Require Lean
to check the join. Resolve references in the preceding context, preserve
binder identity when substituting under `fn` or `all`, and reject escape.
When the source of an argument is unavailable, report the call and missing
slot and accept an explicit override. Freeze this policy across reversal
and an unrelated law.

Compare against independently selected explicit expansions. #1021
`Source.lean` checks resolved occurrences for a supplied explicit body.
#1024 `Receipt.lean` checks captured inputs for one scoped client. Neither
relates fresh shorthand to its expansion. Check that step separately or
disclose trust in the expander. A Lean-only fallback can show inferred
terms with proofs, without promising exact recovery or introducing a core
rule. Measure failures and repairs alongside omitted positions.

I saw the shared brief, issue and prior coordination, with no other
assessment or held-out solution. These were private probes of d3760443
sources on Lean 4.35.0 with existing built imports. No new proof audit,
reader implementation, timing comparison or independent author trial.
