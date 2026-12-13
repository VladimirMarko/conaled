# Binding an open index

Keep `Program` for authors who need a literal target and executable packet recovery. Add a derived theorem that equality of targets implies equality of programs. No extra field is needed. The binder trial alone gives little reason to change how typed variables are represented.

## Checked result

In `Trial.lean` lines 9–29, `letIndex e b` evaluates any base term in the old environment and gives its value to an arbitrary packet body in the extended environment. It emits `.letE e b.target`. The only correctness obligation is the body's existing proof at that extended environment. `Program.execute` applies with every stack tail, and `letIndex_replay` specializes `Program.replay` to recover the dependent result.

For any typed simultaneous substitution between arbitrary contexts, `letIndex_reindex` proves equality of whole programs with substitution on the argument and lifted substitution on the body. Its proof is `eq_of_target_eq rfl`. The new helper applies `LanguagePacket.recover` to both evaluated trees, uses correctness and `recover_fields` to recover each meaning pointwise, then uses `Program.ext`. This argument depends on recovering the entire packet from its fields.

Lines 31–52 substitute x = twice y under let z = succ x at y = 3. Selecting from z gives (8, 8), selecting from x gives (7, 7). Capturing y as z in the latter would give (15, 15). The inspected target retains both the unused let and the shifted reference inside twice. Both replay examples use the universal reindexing theorem.

## What the wrapper buys

The direct control (lines 69–99) uses the same first-order machinery with a separate tree, meaning and correctness hypothesis. Target substitution reduces by definition. Semantic substitution even for an arbitrary meaning takes one rewrite with `Term.Sub.pull_lift` and `eval_substitution`. Direct execution and replay take two proof steps each. The wrapper saves repeating those statements and threading the hypothesis. The compiler proof itself is already shared in both approaches. Most of the binding support comes from `SquareKit/FirstOrderContext.lean` and its imports.

The interface leaves the author responsible for choosing and justifying a particular binding representation. Lines 54–67 prove that substituting the argument directly into the body preserves meaning universally, yet changes the tree even in a single-use example. A client checking only replay would miss this change. Conversely, clients requiring exact program equality cannot freely inline. No execution cost or sharing bound follows from these checks.

A small next test would ask an author to derive the reindexing law for two nested lets with a dependent second argument using only target equality, and then check a separate inlining law at the meaning level. This tests whether the helper repays its setup beyond one operation. No productivity estimate follows from this trial.

## Evidence and limits

Independent binder assignment with the common brief, repository guidance, local interface and existing library sources. No other drafts, integration tests or external assistance consulted. Host configuration details unavailable. Checkout `fed4862f82999882a9db396c7f92007b1d25ad37`, Lean 4.35.0, frozen `Examples/OpenPacket.lean` SHA-256 `02f443b82f0cf1be5def0585433e12e5b58d9cf1caa935f2efb1c11e7495a727`. No budget overrides.

Trial directory `.git/conaled/tasks/903-comparison/binder/`. The first input in `logs-1.input` failed because an unnecessary `dsimp only at eq` made no progress. Removing it and adding the direct and inlining controls passed (`logs-2`). The final version adds literal packets, a target check and general replay. Running `direnv exec . lake env lean -EhasSorry --stdin` from the repository root with `Trial.lean` on stdin passed (`logs-3`). Separate axiom inspection of the main declarations reported only `propext` and `Quot.sound` where needed (`logs-axioms`). These local checks leave integrated acceptance and exhaustive audit to the coordinator.
