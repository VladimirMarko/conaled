# Recover the scoped tree and action before lowering

Independent semantics assessment of #1025 at `a761f7d3ec410f1a1fe1c4effe6f96cf38379cdc` on `cefdd7f5`. Paths below are relative to that tree, with `scope/`, `correspondence/` and `semigroups/` under `experiments/expressions/`.

## Recommendation

Keep the independent whole-file reference check and the proof about the installed public declarations. Replace the two paired program/action patterns with two independent readings. Recover a scoped tree, retaining its bindings, and a small expression for the local action. Give these a direct mathematical interpretation and use one preservation theorem for every pairing. Check that the chosen tree and action are actually the ones installed, even when their combined lowering would conceal a mistake.

The strongest case for retaining the existing approach is that both difficult inductions already have useful starting points. `scope/Compare.lean:7–56` compares a direct indexed tree with the authored binding algebra over **any** binary operation for the original action. `Examples/ScopeLibrary.lean:35–59` relates two folds under arbitrary related fresh assignments. The revised author uses that same hypothesis twice in `scope/challenge/after.forms:82–100`. Neither induction needs a semigroup law. `ScopeLibrary.executes` already proves the stack result for any small carrier, any binary operation and every typed tail.

## A checked limit of recovering programs from code

I changed only the helper `outer` in `scope/words.forms`, moving it just after `local` to keep references sequential. It now weakens its argument exactly as before, then binds the result and returns the newest slot.

```text
(def outer ((V Small) (e (Expr V))) (Expr (More V))
  (local (More V) (beneath language V one e) (here (More V))))
```

The #1021 checker accepted all 53 declarations as `once`. Its client proved the original lowering and execution and returned 01001 on 0 and 1, saving 11. A separate Lean probe proved both

* `user_lower user_example = user_lower (encode id sample)`
* `user_example ≠ encode id sample`

Here `sample` is the unmodified direct tree in `scope/Direct.lean:50–53`. The encoder uses `ref`, `cat`, `local` and a variable map, so changing `outer` leaves that reference tree intact. For inequality I interpreted both raw trees on naturals with addition, both inputs 1, and the local rule “evaluate the body at the seed, evaluate it again at that result, and add both outputs.” Reduction gives **74 for the original and 184 for the edit**. A local returning its newest slot is the identity under one pass and doubles its seed under this second action. Each construction of `outer` inserts such a local.

This is consistent with the narrower claim of #1021. `correspondence/Reader.lean:94–126` tests membership of selected entries, leaving the implementation of `outer` open. `Client.lean:39–59` checks the resulting code. Even exact code equality on that action, for a program executable on *every* input, cannot recover the source tree for reinterpretation. An extension must either recover the extra locals or reject the changed helper with a diagnostic there. Silently decoding it as weakening would be wrong. Keep this case separate from the held-out trial.

## What successful reading should establish

1. Keep `readFile`, sequential freshness, `Corresponds` and the reference comparison for all requested declarations, including proof selections, imported declarations and the existing statement-only treatment of closed `compute`. See `correspondence/Source.lean:24–48,118–153,155–222`. Resolve each type and body against the preceding environment. Use the resolved expressions for semantic reading. A consistent fresh parameter rename leaves their binder indices intact. A different index, argument order or global constant remains visible. Never interpret a host `bvar` as an object-language slot.
2. Specify the admitted fragment by judgments on resolved definitions. A successful check should yield those judgments for the selected roots and their dependencies. Process definitions in order, with evidence for prior references. Verify the fixed signature, arities, slot depths, projections, primitive, branch selectors and wiring by resolved definitions or checked equations. Read program aliases, weakening and constructor applications compositionally. For actions, follow helper arguments such as `emitBoth` by capture-avoiding instantiation or a typed environment. Read the action actually used by `code` and `lower`. Check the value-side selection in `words` and `direct` too when claiming agreement with them. A familiar name or an unrelated valid definition of `action` is insufficient. Reject unsupported dependencies with the declaration, argument or branch and missing rule.
3. Keep the recovered source separate from the installed module. Use root-qualified public declarations as in `correspondence/Client.lean`. Prove that the selected `user_example` equals the recovered tree encoded with independently specified constructors, and that the installed actions satisfy the recovered equations for arbitrary children on the claimed carriers. Compare the actual targets, lowering and input order of `user_run`. A file-specific derivation by reduction or generated proofs of local equations is useful. Avoid an encoder that uncritically calls the same suspect helper. These checks complement the source derivation, since equality after reduction also loses explicit choices.

`check_sound` should identify the same recovered tree **and** action used in these proofs. Keep capture, evaluated checker success, serialization of the selection, pinned dependency closure and stable loaded objects as explicit premises as in `docs/research/language-programme/correspondence.md:136–145`. #1024 can address materializing the evaluation. No arbitrary interpretation of Lean kernel expressions follows.

## The reusable proof to try

Use `Tree V` with variables, binary combination and a body in `Tree (Option V)`. Interpret a local by supplying its evaluated seed and a function taking a fresh value to the body evaluated under the extended environment. As a first restriction let a local action expression use the seed, application of the body to any action expression, and binary combination of two expressions. One pass is `body(seed)`. Two passes combine `r = body(seed)` with `body(r)`. This keeps order, repeated calls and dependencies explicit. Keep ordinary combination fixed for this fragment. The dummy value passed to an empty assignment cannot be observed through any index in `Fin 0`. Reject real uses of that value outside this role or add an explicit related parameter.

* Induct on the action expression. Given related seeds, functions sending every pair of related arguments to related results, and binary operations preserving the relation in both arguments, the two action evaluations are related. The body case applies the function hypothesis to the recursive result. This derives the local compatibility law.
* Induct on the scoped tree, generalizing variable type and both environments. Require pointwise related lookups. At a local, relate the seeds, then apply the body induction hypothesis at **each** related pair of new values, preserving the same inherited relation. The second body call replaces the newest value with the first result and leaves older slots unchanged. A proof for only the original seed misses this use. For the separate encoding comparison generalize the variable map as in `scope/Compare.lean`. Lift it through `none` and `some`, and use `Algebra.rename` for weakening, including zero new slots. Alternatively discharge `Compatible` and reuse `transfer` on raw trees, retaining the independent encoding comparison.
* Take the code algebra with `binaryCall` and projections and the value algebra with any binary operation `f`. For each fixed input pair use the relation `binaryValue A f c x y = v`. Projections satisfy it and a call preserves it by evaluation. Thus **one code term chosen before the inputs** realizes the direct reading for every input pair. Derive exact installed lowering equality via the encoding comparison specialized to code, or independently check that equality per module. Rewrite the installed run and apply `executes` to obtain the direct word paired with the original tail for all tail types and inhabitants. No preservation of sharing, costs or reconstruction from the result follows.

Direct indexed syntax gives a compact independent meaning but leaves source recovery open. The restricted compiler can derive the laws above for new combinations without asking authors to redo proofs. An author-supplied action outside that algebra needs an independent meaning, evidence connecting the selected definitions to it, and a local compatibility proof or a weaker proof covering all reachable calls. A type alone supplies no comparison between independently chosen code and word functions. `Compatible` is sufficient and may be stronger than necessary on unreachable children. Avoid requiring an all-model interface for a single declared target.

## Transfer and trial

For a second consumer take the free magma with variables as leaves and forks as combination. Use the same relation proof with evaluation into any binary algebra to recover the direct reading from the resulting tree. One-pass elimination is substitution as in `semigroups/Direct.lean:40–45`. For a repeated body substitute afresh into the original body with inherited variables fixed. Apply `semigroups/laws.forms:30–56,60–89` only afterward to compare interpretations under associativity. Rebracketing preserves those words but changes the binary call tree. This transfer is proposed, not checked here.

Freeze the grammar, support, allowed equations and diagnostics before a fresh program is chosen. Cross old and new trees with fixed actions, then change just the action on the same tree. Include an older slot under a new one, a fresh host parameter spelling, a well-typed edit whose actual runs agree at one pair and differ at another, and a mismatch between source and installed choice. Retain the ordinary route. Count author edits, supplied equations, generated proofs, failures, reviewable selections and replay costs separately. A cache may preserve resolution across an action change while needing new code.

## Evidence and limits

I inspected the pinned files and ran the helper probe privately with existing built imports, omitting the library build in the copied checker script. `lean -EhasSorry -j1` checked the probe. Direct reflexivity for the code comparison reached 200,000 heartbeats. Rewriting with `same_code sample` and `Correspondence.lowering` passed at defaults. The probe used the first 57 lines of `scope/Compare.lean` plus the comparisons above. Private evidence under `semantics/` includes `edited.forms`, `replay.log`, `test/live/Probe.lean`, `measure.log` and `final.log`. This was a focused check without an integrated build or exhaustive audit. The proposed family proofs, held-out exercise and effort measurements remain open.

I had the shared brief, issue text and earlier coordination messages about related scoped experiments, including the emission-order control. I had no prior role in this assessment and read no other #1025 assessment.
