# Recover a scoped action by supplying a law

**An author can extend the semantics without adding a syntax case for
the new operation.** In this trial the author writes an iterator,
proves that it commutes with changes of interpretation, and applies
the proof to the code and word interpretations. The ordinary emitter
and binary compiler are unchanged. A second reader fixes the interface
and reads the program. The supplied law lets a Lean client recover
the meaning of a local by applying the installed operation to constructors.

Use the [finite reader](../family.md) for actions it can already read.
It derives the law without an authored proof and gives an independent
reading of the action syntax. Here the reader identifies the action
and its evidence, while the meaning of the action comes from the
installed definition and its proof. Neither route needs a general
notion of model in the core.

## What the author writes

The [author file](../../../../experiments/expressions/law/author.forms)
uses the [tree fold and induction rule](../../../../Examples/FreeAlgebraLibrary.lean)
already used for [semigroup identities](../semigroups.md). A leaf stands
for one application of the body b. A fork composes its left endofunction
followed by its right one. Start at f(s,s) where s is the seed and f is
the binary operation. Changing the count means changing one tree.
Only positive counts are represented by this particular encoding.

For an arbitrary map k preserving the seed, body and binary operation,
`loop` proves by tree induction that k commutes with iteration. The
induction hypothesis quantifies over every starting value. At a fork
the right hypothesis is needed at the **result** of the left iteration.
The theorem `law` then transports the initial f(s,s). No associativity,
decidable equality or host theorem about this particular iterator is
needed. The handler quantifies over small carriers so its type lives
in `Large`. The law lives in `Truth`. The existing
[dependent package](../../../../Examples/EvidenceLibrary.lean)
stores the operation with its proof. The author selects both through
`active` and `activeLaw`.

For each input pair, relate code to a word by evaluating that code.
The branch proof `localLaw` applies `activeLaw` to that evaluation map.
Related children give the seed equation and the body equation at
every fresh input and its image. The author invokes the existing
[contextual transfer](../../../../Examples/ScopeLibrary.lean) to prove
`translated` on arbitrary raw terms. With stack compilation correctness,
`verified` equates the installed run with direct interpretation for
every term, input pair, stack shape and saved stack. See
[`all_terms`](../../../../experiments/expressions/law/LawClient.lean).
This route uses no recovered recipe.

## What the second reader adds

1. The [reader](../../../../experiments/expressions/family/ReadPlan.lean)
   shares the entire program reader, interface comparison and declaration
   checks with the finite route. In law mode `selectProgram` requires the
   blue branch to apply `active` to the actual operation, the seed and
   the function using the newest slot. It requires an explicit proof
   named `activeLaw` with the claim `Natural active`. It does not
   interpret the algorithm inside `active` or accept just any well-typed
   alternative wrapper.
2. [Recovery](../../../../experiments/expressions/law/Recovered.lean)
   checks the law against the universal contract for an arbitrary
   handler. The recipe is the installed handler applied to the constructors
   for seed, body and pair. A separate check of the resolved body of
   `recovered` requires exactly `derive user_active user_activeLaw`.
   Replacing a theorem by a proof of the same proposition can leave
   the mathematical result unchanged.
3. [Installation](../../../../experiments/expressions/family/Installation.lean)
   needs the local equation for just two operations, constructing code
   and appending words. The proof of `encoding` now explicitly applies
   the equation at each binder before using the recipe relation on
   its children. The [finite client](../../../../experiments/expressions/family/Client.lean)
   supplies both equations by computation. The law client derives both
   from the named proof. Neither needs the program's expected answer.
4. The [correspondence theorem](../../../../experiments/expressions/law/LawClient.lean)
   gives the installed source encoding of the selected tree, exact lowered
   code, direct meaning and execution for all inputs and saved tails.
   It assumes success on supplied snapshots and agreement of the emitted
   tree with the selection. The executable driver still captures records
   and emits the tree. The [kernel receipt](../materialize.md) closes a
   different instance. This check neither replays all capture in the
   kernel nor compares the entire transitive dependency graph.

## Which law is necessary?

For a handler H, quote H by choosing the algebra with the three
constructors as its operations. Write q for the resulting recipe.
The [separation proofs](../../../../experiments/expressions/law/Separation.lean)
compare four requirements.

| Requirement | What follows |
|---|---|
| H commutes with every map preserving seed, body and binary operation. | H is natural. There is a unique recipe representing it in every small algebra. |
| H commutes just with evaluation maps from the recipe algebra to every interpretation. | Equivalent. These maps preserve all three operations. Conversely use q and the graph of any preserving map in the [recovery theorem](../../../../experiments/expressions/family/Expansion.lean). |
| q represents H at the code and word operations, on all seeds and bodies. | Enough for both installation equations. Strictly weaker than naturality. |
| H preserves the graph of code evaluation at each input pair. | Enough for a compatibility proof with the fixed branch wiring. Strictly weaker than exactness at both operations. |

The two strict distinctions use classical equality tests at arbitrary
carriers. They concern the Lean interface for handlers. No claim is made
that the author fragment can define such tests.

* Return b(s) if f(s,s) equals f(s,b(s)), and s otherwise. Quotation
  returns the seed. Both binary syntax construction and append admit
  left cancellation, so this agrees with the seed in both models.
  With left projection on Booleans, false and negation, it returns true.
* Choose the parenthesization of three copies of s according to whether
  b(s) equals s. The two orders agree on words by associativity, which
  suffices for graph preservation. The identity body on the first
  input chooses different code from the quotation.

**The target has a separate obstruction.** For nonempty inputs,
[`eval_related`](../../../../SquareKit/FirstOrderComparison.lean)
applied to the invariant that the first word is nonempty rules out
an empty result for *every* binary term. Append preserves the invariant.
Stack compilation transfers the result to every saved tail. This
excludes a constant empty operation even if one looks outside the
image of quotation. With an empty first input the first projection
can return the empty word. Merely lacking a naturality proof does
not imply an obstruction of this kind.

## Cost and controls

The [replay](../../../../experiments/expressions/law/replay.sh) crosses
one or two iterations with a nested program and a single local
whose body pairs two uses of the slot. It also emits independent
finite versions by spelling out the applications. The finite files
omit the general law, iteration and the author's separate all-term
proof. [Compare](../../../../experiments/expressions/law/Compare.lean)
checks equality with each corresponding finite plan, exact lowering
and the stack result. The two installations are in separate Lean
projects. The comparison imports the other reader's plan, without
importing two modules with the same generated names.

| Program | Iterations | Binary calls | Author bytes | Finite bytes |
|---|---:|---:|---:|---:|
| Nested | 1 | 13 | 9,004 | 3,800 |
| Nested | 2 | 73 | 9,041 | 3,820 |
| Duplicate | 1 | 3 | 8,974 | 3,770 |
| Duplicate | 2 | 7 | 9,011 | 3,790 |

For the two-step nested example, 2,476 bytes cover the library,
iteration, chosen count, package and proof. The separate code-to-word
argument with its support costs another 2,762 bytes (from eval to
before Result, plus verified through the end of the file). The generated
Lean files occupy 49,484 and 22,537 bytes respectively including the
encoded source. After setup the count change adds 37 bytes in one
definition. The finite version grows by 20 bytes in the branch itself.
The law route is worthwhile for reusing an abstraction across clients
and proving a theorem for unknown counts. These small examples favor
the finite route for brevity. This is a rehearsal by authors familiar
with the previous trial.

On a warm run with fresh projects and one Lean thread, compilation
of a generated project took about 1.3 seconds for finite and 1.5 for
law mode. The reader took about 7 seconds including process startup
and loading the reference and project. Compiling the selection,
installation and client took about 3.7 and 4.8 seconds respectively.
This excludes support compilation, the optional comparison, cost
proofs, audit and fault controls. The replay prints all three stage
times. These local observations are not a speed guarantee.

The [iteration proof](../../../../experiments/expressions/law/Iteration.lean)
identifies the unique recipe of the iterator for every tree. Quotation
has one body node per leaf plus the starting pair and its two seeds.
The duplicate body copies the preceding open term at each application.
The [stack cost proof](../../../../experiments/expressions/law/Dispatch.lean) counts binary dispatches. The duplicate case takes 2^(n+1) − 1 calls,
counting the initial pair, at every tail shape. Dropping the slot
for the second input instead costs zero calls after one or more iterations.
These counts exclude structural instructions, append work and physical
allocation. A shared source name, sharing of a host value, and sharing
of its computation in generated code are different questions. Follow
[#609](https://github.com/VladimirMarko/conaled/issues/609) for explicit lets.
An optimization changing the code needs a value and tail comparison
in place of exact code equality.

The [design challenge](brief.md) supplied three independent probes.
[Foundations](foundations.md) located the two strict implications and
the nonempty invariant. [Authoring](author.md) demonstrated the package
and the all-term proof, which the trial uses. An independent pilot
also obtained a law by induction on trees of endofunctions.
[Evidence](evidence.md) showed why checking the proof declaration alone
misses a replacement in the client. Its cost control starts from a
single seed. The installed iterator starts from a pair, accounting for
the extra factor of two in the count plus one. The combined tests
reject a stale selected tree, a different branch wrapper, a changed
proof reference in the installation, and a substituted proof at the
host recovery application. Explicit reselection succeeds. This is
evidence about those interfaces, with no general validation of arbitrary
downstream proofs.

## Replay

From the repository root run

```sh
bash experiments/expressions/law/replay.sh
bash experiments/expressions/family/replay.sh
python3 scripts/forms.py check experiments/expressions/law/author.forms --explicit
```

The final command works independently of either driver. The first
prints an evidence directory. Inspect `nested2.forms`, the corresponding
`finite-nested2.forms`, their project directories and the negative logs.
A successful replay includes expected rejection messages. The second
command exercises the earlier reader and its independent variations.
