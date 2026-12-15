# Compiling named uses for ordered queries

**Keep the checked named selection and try a producer that emits a fixed
network and a proof for each distinct invocation.** For an experiment that
already generates Lean declarations, this puts scheduling and memoization in
the generator. A mistaken hit has to pass a local proof at the requested
binding. For a library that must accept new rows at runtime without another
Lean build, prefer the proposed growing evaluator and prove its cache
invariant once. The query interface can be identical.

I inspected revision `fd860767126dba83a476f2fae34a7332c557ed75`. Paths
beginning with `named/`, `family/`, `sharing/` and `law/` are under
`experiments/expressions/`. This is a paper assessment. I saw the shared
brief, issue, inherited coordination messages and published prior work on
#1049 and #1069. I had no prior role in #1087 and read no other assessment
for this decision. I ran no builds, audits, benchmarks or generated trials.
The proposed proofs, counts and tests below remain to be checked.

## Where the choice matters

The strongest reason to keep the growing evaluator is that
`Examples/WordNetwork.lean` already has almost exactly the needed local
operations. `add` returns an address, `result` relates it to both operands
under any operation, and `persists` keeps valid old pairs through an append.
Prove each row preserves the invariant on the incoming table and establishes
the result in the extended world. A hit needs the same row, action and slot
references in the same build or a proved extension. Numeric addresses alone
are local to a plan. There is no need to decide equality of arbitrary
payloads or functions. Keep the two external inputs as distinct references
even when both are empty.

There are two traps in extending the existing consumer. `named/Link.lean`
lines 6–35 fix the two lengths and addition. Reusing that result for order
is unsound. Calling a function stored at every positive depth as in lines
54–63 also leaves repeated applications under one binding. At the other
extreme, `sharing/Emit.lean` lines 15–38 preserve local sharing with
`letE` but recursively emit both operands of a concatenation on the tree.
Running this on the projected tree can lose the named sharing before the
network builder sees any code.

## A fixed plan with local proofs

1. Keep `NamedRows.select`, `handoff` and `verify` in `named/UseTable.lean`,
   the `chosen` projection and the inspection of the actual proof application
   in `law/Recovered.lean`. Generate the extra module from the same rows.
   Follow each reachable call with a vector or persistent stack of references.
   Emit names for environments, gate prefixes and call results. Compare
   reference vectors structurally or intern equal extensions of equal
   parents. Two independent allocations of an equal vector can otherwise
   miss. Fix the action for the whole pass.
2. Start with `Wiring.start`. Each scheduled pair gives an equation for one
   new prefix via `add`. Name its resulting reference. For each prefix
   derive once that all its `Holds` pairs persist to the final plan. Work
   backwards using `persists` and the next prefix's theorem. This lets
   each local `result` proof apply to the final plan. Require valid operands
   in the allocating prefix. An out-of-range `pin` silently denotes the
   neutral port, and a later gate can make the same number valid. Checking
   only the final numerical range would miss this error.
3. For a selected row tree t, assignment of valid references ρ and output r,
   prove in that one final plan that r holds
   `t.read recipe op (fun i => value (ρ i))` for every carrier, input
   interpretation, neutral value and binary operation. Here `value` uses the
   final plan. Input and current slot select an existing reference. Weakening
   drops the newest slot. A pair uses its gate equation on the two earlier
   proofs in order. For `repeated 2`, use the seed proof, pair the seed
   with itself, then use two body proofs extending the same outer assignment
   first with the doubled seed and then with the first body result. These
   are precisely the equations of `family/Family.lean` lines 14–17 and
   44–53 and `law/Repeated.lean`. No new preservation assumption is needed.
   Use `quote_count` and the concrete count as in `named/Observe.lean` line 6.
   Changing the handler requires a checked identification again. An arbitrary
   recipe would require recursion on its seed, pair and body cases.
4. Name each proved invocation once and refer to its lemma at each use.
   Reusing a lemma at a different assignment requires an explicit transport
   argument unless the indices agree by conversion. Retain the original
   occurrence ledger separately. A value proof cannot detect substitution
   of a definitionally equal alias. If exact provenance of the extra
   schedule is claimed, check its ordered sites and their targets against
   the ledger too. The old verifier checks only the original links.
   Preserve both mutation controls at the end of `named/replay.sh` and
   add a stale second body result and a reversed gate to the new checks.
   Keep capture and the association with installed artifacts explicit as
   in `named/Observe.lean` lines 41–52.

This arrangement removes any need to trust a particular cache policy for
value correctness. Proof size and verification time remain risks. Naive
suffix proofs cost quadratically many applications, and unfolding a large
tree or reducing the final network inside conversion can destroy sharing.
Measure declaration bytes, elaboration and checking independently. Test
that the runtime entry projects just the plan and root. A verified result
alone gives no upper bound on work done by an external producer. Instrument
hits, misses, visits and actual generated declarations separately.

## A client that distinguishes the choices

At depth one let H₀ be `outer xref`, and Hᵢ₊₁ concatenate two uses of
Hᵢ. Take `local yref (cat here Hₙ)` with the installed two iterations.
Writing X for 2ⁿ copies of x, the result is yyXX. Swapping the two body
operands gives XXyy. On x = 0 and y = 1 the length and both counts agree
but the first and last letters change. Check the boundary positions, first
miss and empty inputs as well. Rebind initially equal payloads to unequal
ones without rebuilding the network.

Assume one fresh gate per executed pair, no gate interning or pruning, and
distinct slot references for the two body invocations. Without open reuse
each Hₙ invocation executes 2ⁿ − 1 pairs. With full assignment keys the
two traversals together allocate 2n gates for H, plus one seed pair and two
body pairs. A proof that H ignores the current slot reduces this to n + 3
gates overall. This last result follows by dropping the current slot at H₀
and transporting both children inductively. A generator can reuse one
lemma quantified over that unused slot. Test the full key first, then use
this example to decide whether proving support projections is worth the
extra work. As a negative control replace H₀ by `here`. Starting at y,
the output now contains 2(1 + 2ⁿ)² copies of y. Reusing Hₙ across the
two calls by depth alone gives only 2(1 + 2·2ⁿ) copies. Check nonempty y.

A separate obstruction holds even for perfectly shared schedules. Nest d
locals, each seeded by the current slot, with outermost seed x and innermost
body the current slot. On a singleton seed let the length multiplier with
zero locals be 1. Each additional local has multiplier twice the square of
the preceding multiplier. Thus the output has 2^(2^d − 1) letters. Any
two-slot binary concatenation network on singleton inputs and empty neutral
port needs at least 2^d − 1 gates since each gate can at most double the
previous maximum. The abstract syntax uses linearly many nested constructors.
Written scope annotations, reader budgets and name bytes are separate.
This is a family in the mathematical grammar, with only bounded instances
claimed as proposed reader tests. Keeping open circuits and substitutions
as the final representation could postpone that expansion, but then the
existing positional index would need a new account of calls and captures.

## Reuse and author effort

For either producer, specialize the root theorem to lists. Factor the proof
of `Examples/WordLookup.lean` lines 34–45 at its actual requirement, a
valid root with the desired expansion. Reuse `indexed`, `size_index`,
`View.Valid.get_eq` and `info_eq`. Combine with `SuppliedLaw.execution`
for arbitrary installed words and saved tails. A direct builder never
runs a saved stack. Do not attribute the stronger handle identity theorem
`Wiring.saved` to a different interpreter. Keep `named/Small.lean`'s
independent tree comparison and manual assembly, and compare all positions
on small trials.

A second client can use the same plan for `Layout.make` and `lookup_eq`
in `Examples/WordRefresh.lean`. The one-entry memo stores an address for
both lengths and position under a fixed layout. Fetch from current payloads
and reset on plan replacement. Charge query depth, payload access, input
reading and measure bits separately. A whole-word monoid as a small test
oracle expands the output. Count retained capture cells and their reference
bits, temporary stacks, key comparison work and proof text apart from the
final gates. Full copied keys cost the sum of the environment sizes over
distinct invocations. Named parent extensions can avoid copying but still
require lookup and equality accounting.

Neither approach requires new per-program source syntax, proofs or manual
slot bookkeeping from the author. A second compiled target could instead
receive a schedule of `letE` bindings, one per gate, and use the ordinary
categorical compiler plus `Wiring.expansion`, `size` and `saved`. That
buys a reusable code object and exact handle guarantees for that route.
It needs a new schedule-to-code correctness proof. Test a chain that
appends the original x at every step. With an ever-growing let context,
each access to x under i lets costs i projections by `FirstOrder.lean`
lines 77–82 and `Applications/Stack/Machine.lean` lines 111–112.
The sum is quadratic even with linearly many gates. Keep this route for
a client needing emitted code. For ordered observation alone, compare the
two direct producers by generated size, proof costs and reuse on the
unchanged author files before choosing a wider library interface.
