# Two peels, initial project assessment

**Retain the small project interface for this class of finite binding languages.** I supplied the signature, scoped constructors, two interpretations, an open-term comparison, a nested term and the installation proof entirely in project forms. **No additional ordinary Lean provider was needed.** This depends on being able to name Lean library declarations and get substantial help from Lean's elaborator. I would publish an explicit structural induction lemma in the library and a short example before offering this as a convenient author experience.

## What ran

From the repository root run

```sh
d="$PWD/.git/conaled/tasks/1149-smaller/project-work"
bash "$d/replay.sh"
bash "$d/audit.sh"
```

The first script builds only the supplied Starter locally, emits if necessary, compares and rechecks the generated files, inspects the installation and runs test.sh. The second checks the generated modules locally and compiles a downstream consumer. The direct CLI invocation for one pair is

```sh
LEAN_PATH="$d" direnv exec . python3 scripts/forms-project.py run "$d/Peel.forms" go 01 1
```

Both scripts exited 0. See replay.log, audit.log and the corresponding .exit files. Checked output follows.

| First | Second | Output |
|---|---|---|
| 01 | 1 | 0111 |
| 10 | 1 | 1010 |
| - | 01 | 0101 |
| 0 | 11 | 110 |
| 1001 | 10 | 011010001 |
| - | - | - |

The first two distinguish order with equal lengths and bit counts. The fifth distinguishes a nonempty inner tail from the whole outer tail.

The file names records the exact selection checked by inspect. The term in Projects.P_Peel.entry_go is Entry.mk applied to Projects.P_Peel.user_execute, Projects.P_Peel.user_expected, Projects.P_Peel.user_checked, Starter.parsePair and Starter.display, in that order, with types inferred. In audit/Installed.lean, Installed.selected verifies the execution projection, installed_spec identifies the installed relation in both directions with an independent list pattern match, and installed derives the answer **from the actual entry's correct field**. The proof covers every pair of lists including arbitrary tails. This file is a downstream test, never a project import. The CLI prints axioms for each user definition and proof. The general and selected correctness proofs use only propext. The installed record and dependent tests report propext, Classical.choice and Quot.sound. These are focused checks, without a repository build or exhaustive generated auxiliary audit.

## Why the construction works

* Elim.forms exports list case analysis and structural induction on raw scoped syntax for any signature. Its last line partially applies Expr.recOn. The expected result type gives the two cases ordinary explicit context binders.
* Peel.forms lines 53–74 give the language. False is concatenation. True is peel, with success, subject and empty children in that storage order, depths 2, 0, 0. The public constructor accepts subject, empty and success. The first two use beneath to move under zero-slot extensions. Only success has new variables. All old variables remain in the right summand. The subject can itself be any open term.
* Lines 76–100 specify words by ordinary append and word cases. A separate algebra builds functions that prepend to a suffix, composing functions at concatenations and forcing the subject with an empty suffix at peel. Both use meaningOf, with distinct actions and carriers. The slot convention is shared, first slot singleton head and second slot tail. The selected arm supplies the whole answer.
* Lines 102–167 prove that **every** suffix gives the specified word appended to that suffix. The relation covers arbitrary related environments including old and newly bound slots. A child is related for every pair of related assignments of the required arity. The operation law consumes these hypotheses. Structural induction supplies them using sum elimination. Instantiating at an empty suffix proves user_correct for every variable type, assignment and Raw term with no admissibility hypotheses.
* Lines 169–202 name the old variables under successive peels and build selected. A separate answer splits x into empty, singleton and at least two bits. For h :: k :: u the result is u ++ (h :: k :: (y ++ (k :: u))). The proof chosen does list cases and definitional reduction in the word algebra. The entry proof composes correct and chosen. The formula does not call either evaluator.

## Accounting

| Source | Lines | library | from | def | prove | entry |
|---|---:|---:|---:|---:|---:|---:|
| Elim.forms | 27 | 18 | 0 | 0 | 2 | 0 |
| Peel.forms | 202 | 50 | 2 | 50 | 15 | 1 |

The 68 library occurrences resolve through the one supplied Starter module to **54 distinct declarations**. Seven are Starter bindings, 20 are SquareKit.Author, four are lower-level SquareKit.DependentTheoryMaps declarations and 23 are ordinary Lean declarations. There are also two project imports and the entry mechanism's implicit ProjectEntry import. No use form occurs. Generated Lean in generated/ is translator output, not an additional provider. Ordinary Lean outside the supplied inputs was used for #check discovery and six downstream test theorems plus their expected-value function. Lean handles universes, implicit arguments, dependent motives, conversion, checking, code generation and execution. The project proofs use applications and lambdas, without tactic blocks or compute.

## Attempts and assistance

No new library, name hint, proof sketch, help request or other author contact. I inherited earlier session coordination messages, including descriptions of other binder tasks, the held-out weave request for a different trial, and the hashes of this setter's three documents. I saw the local decision summary, the specified echo examples, project guidance, the CLI and allowed starter dependencies. I had no prior implementation of these peels. I did not consult the other submissions, withheld change or setter tests. The author and coordinator share a host context. I have no independent configuration measurement. No trial time or token cap was set.

1. attempts/early contains a discovery #check file, with a failed Fin.zeroElim lookup and successful Fin.elim0, and the initially absent entry run in red.log.
2. The first substantive obstacle was implicit context insertion in the recursor. Elim0.forms and elim.log show that passing explicit cases to Expr.recOn inserts an inaccessible implicit V, so both cases have the wrong type. The next attempt initially reused a bound V, rejected by the translator in elim1.log. Renaming and ascribing the partially applied recursor through an identity helper worked in Elim1.forms and elim2.log. The shorter final Elim.forms uses the theorem statement alone for that ascription. This is a typing and discovery issue.
3. attempts/a through attempts/e preserve project snapshots, logs and exits at syntax, carrier relations, all-term agreement, installation and final direct case elimination. All five checked. I replaced unused lambda arguments in a with a generic choice and removed the case wrapper in d to keep branch expressions directly inside case elimination. The first positive run used d.
4. Deliberately reversing executable concatenation failed at cat_ok in attempts/swap. Substituting the inner tail for the final outer tail failed at chosen in attempts/drop. Both check exits are 1. They exercise distinct proof obligations. They are negative tests, excluded from the runnable project.

Starter, Echo and the supplied brief/request hashes are recorded in baseline.txt. The shared checkout advanced during the trial. The static import walk in inputs lists the 16 repository modules, whose sources, CLI, translator, inspector and toolchain had zero diff against dcf1aa82b4ee92a67a595fc6f17e5eb01cc59177 at final check. The trial used Lean 4.35.0 and prebuilt repository imports.

## Decision limits

The strongest concern is that authoring the basic proof depended on knowing how to get Lean to infer an implicit context by **leaving both cases unapplied**. The issue appears only when proving a genuinely open property. The long repeated dependent types in app_ok and 68 library lines are real costs too. The smallest repair is to expose the signature-polymorphic structural theorem at Elim.forms lines 21–27 and demonstrate its explicit case order. That preserves ordinary use, alternate interpretations and the visible caller proof. A second candidate would be a generic theorem lifting operation compatibility through this particular fixed-carrier fold, if repeated demand justifies it.

A discriminating test would give fresh authors the same imported declarations, with or without the explicit induction lemma, and require an unfamiliar binding profile and a second carrier. Compare first working open proof, number of context adapters and remaining operation laws under the same task and assistance. This trial supplies no comparison with ordinary Lean effort, no general result about context-dependent target carriers, no cost bound for execution, and no proof of parser, compiler or runtime correctness. Both semantics rely on the same scoped fold and slot convention. The independent answer and installation checks are specific to the selected term. This result alone gives no reason to add a primitive peel to the core.
