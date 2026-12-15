# Named uses and the handoff to Lean

**Keep the author's definitions. Make the checked object an ordered table of
open programs.** Use named Lean trees as a view for existing clients. Require a
separate check that this view uses the selected names at the selected sites. No
new author syntax or general graph evaluator is needed to test this decision.

I inspected
[980efb02](https://github.com/VladimirMarko/conaled/tree/980efb02c25c493a8f0b08948dab8022a85e164e).
Paths below start at `experiments/expressions/` unless indicated. I had no
prior role in #1049. I saw the brief, issue and inherited coordination
messages, including related work on edits. I read no other #1049 assessment and
ran no builds or experiments. The proposed checks and cost predictions remain
untested.

## Where the representation matters

The repository's `scripts/forms.py` emits a reference by lookup and introduces
each definition after translating its body. `correspondence/Source.lean` checks
explicit bodies in the preceding scope. This already supplies an order for
dependency checking. Keep whole-file validation, including unrelated
declarations. Apply the narrower program grammar only to the reachable program
rows.

In `family/ReadPlan.lean`, `program` follows both occurrences, discarding each
name. Memoizing its result alone still leaves `family/Check.lean` printing both
subtrees and `sharing/Emit.lean` lowering both children of every `cat`. For the
proposed family the seed path costs 2N + 7 reader steps, counting the example
reference, local, N + 1 row references and cats, alias, xref and input. At 64
the first descent exhausts 128 steps. This is distinct from the per-expression
parsing limit in `correspondence/Reader.lean`. Compare ordinary successful
selections at small N. Treat acceptance beyond the old guard as an extension.

## Which check buys which guarantee?

* Check each reachable row against its resolved body, preserving the
  declaration, constructor path, ordered operands, explicit weakening and
  required depth. References must select earlier rows at the required depth.
  Compare the installed generated row bodies and root against this expectation
  without unfolding references. Change just the right operand of generated row0
  from twin to alias, holding the source and Project fixed. Even the root
  encoding equality can survive. The independent comparison must reject at that
  operand. Separately, start from two valid files differing only at this
  operand. Edit twin in both to use yref. Unequal singleton inputs now
  distinguish the results. This is the continuation test of `Stable.least` in
  the repository's `Applications/Incremental/Future.lean`.
* Derive encoding equalities by constructor congruence from earlier rows. This
  recovers `family/Installation.lean`'s program obligation and preserves
  `law/LawClient.lean`'s exact direct lowering and arbitrary tails. Retain the
  active invocation check, explicit proof comparison and `law/Recovered.lean`'s
  inspection of the actual specialization. The iteration optimization also
  needs the recipe identification in `sharing/InstalledShare.lean`.
* A runtime comparison still trusts capture and the link to imported artifacts.
  If a closed acceptance theorem is needed, replay the table checks on captured
  records as in `materialize/Receipt.lean`. This moves validation into the
  kernel while leaving capture external. The #1032 checker in
  `frontier/Frontier.lean` can check additional supported dependency records
  across installations. Its coverage theorem alone gives neither a typed
  program interpretation nor permission to reuse a result.

## If the named trees still expand

Try interpreting each row once into an open function of its slots, with earlier
functions available by typed index. Prove agreement with `Tree.read` for every
assignment by induction over rows, using `Recipe.related` at a binder. This can
bypass generated tree declarations for execution. It still needs the occurrence
table for edits and an encoding bridge for exact lowering. Calling an earlier
function twice still duplicates work.

For the large test, bind each depth-zero doubling row's result once per input
pair and fixed action. Count calls and test natural addition. With two
iterations, row0 gives 2x and every successor doubles it. At outer value v,
`inner` gives v + x. The inner local doubles that seed then adds it twice more
via `reuse`. Apply v ↦ 4(v + x) twice starting at twice rowN. Setting x to one
exposes a cached `inner` from the wrong invocation. Reserve broader value reuse
for a proof covering all captured inputs and dependencies.
