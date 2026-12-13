# What contextual LF buys for packet lets

Keep the certified Lean target. Use contextual LF as a concrete design reference for the source binder. In `Packets.bel` the author can check how arbitrary simultaneous substitutions pass through a let without programming weakening or proving a lifting lemma by induction. This gain concerns syntax. The frozen Lean interface already connects every accepted extension to an exact target tree, all stack tails and packet recovery through `Program.correct`, `execute` and `replay` in `Examples/OpenPacket.lean`. Those guarantees remain valuable even if the source representation changes.

## Checked boundary

The trial defines two LF sorts. Contexts contain only `idx` variables. Natural expressions have zero, successor and doubling. Packets have `standard` and `bind`, with an LF function from `idx` to `packet` as the body. These are syntactic constructors. The following checks all use total declarations.

* For any such contexts g and h, substitution S assigning h-expressions to g-variables, E in g and packet B in g,x, `under` checks
  `(bind E (λx.B))[S] ≡ bind E[S] (λy.B[S↑, y])`.
  The proof tags the original tree with `mark`, then substitutes in that witness. Beluga checks the resulting type against the displayed right side. The author writes `$S[..], y` explicitly for weakening and extending S. The tag alone expresses no semantic property. `staged` substitutes again by arbitrary T and checks the index against one lift of the composite.
* `beta` **defines** an object-language step from `bind E B` to LF application `B E`. The declaration `instantiate` substitutes in this step witness. In particular Beluga checks the result index `(B[id, E])[S] ≡ B[S, E[S]]` by conversion. No reduction of the LF constant `bind` is assumed. `unused` recovers any weakened packet P and `used` gives `standard (twice E)` for arbitrary E.
* `swap` exchanges a and b under nested binding. `openTerms` replaces them simultaneously by `succ x` and `twice x`. After one step the result is `bind (succ x) (λz. standard (twice x))`. The input binder also used the name x. Changing only the expected result to use `twice z` gives a type error with free x in the inferred type (`Captured.bel`). This tests the actual application of `instantiate`. It is not a proof that every conceivable encoding avoids capture.

## Cost and next test

The setup includes the two sorts, schema, tag and step families. Two general transformations and one composition check use a single witness substitution each. The four clients still supply contexts and explicit substitutions. Lean has already paid for general typed substitution in `SquareKit/FirstOrderContext.lean` (`subst_comp`, `Sub.lift_pair`, `Sub.eval_substitution`). The last of these also compares evaluations. The LF checks cover a smaller grammar and establish no such comparison. Interpreting `standard` as returning payload zero at index e+1 would leave every LF check unchanged while disagreeing with the required payload e+1. There is no LF model of Fin, arithmetic, target code or execution here.

Next, map the open fragment to the frozen typed tree, keeping actual lets, and verify that mapping commutes with substitution under a binder. Require the nested free-variable case to replay the selected packet in Lean and a changed payload to fail comparison. This would test the extra translation and proof cost before choosing a source representation. No migration or timing advantage follows from this trial.

## Replay and exposure

Run in the directory containing both files, with `BELUGA` set to the executable. In the trial the directory was `.git/conaled/tasks/903-comparison/lf` and the executable relative to it was `../nix/beluga/bin/beluga`.

```sh
"$BELUGA" Packets.bel
"$BELUGA" Captured.bel
```

The first exited 0. The second exited 1 with the expected mismatch above. Incremental checks of the signature and `under`, step and clients, open replacement, totality annotations and composition all succeeded. No unplanned failed attempts. Nix package Beluga 1.1.3, executable SHA-256 `02d6e482f01eaca82416f3f5d1a1bc5b7fb9a8c4fe3e7442750aa61e5ef776d3` (help reports version n/a). No overrides or Lean build. Read the shared brief, project guidance, frozen interface and relevant library code at fed4862f82999882a9db396c7f92007b1d25ad37 with Lean 4.35.0 and untracked interface SHA-256 `02f443b82f0cf1be5def0585433e12e5b58d9cf1caa935f2efb1c11e7495a727`. Syntax references included the [Beluga contextual LF manual](https://beluga-lang.readthedocs.io/en/latest/common/contextual-lf.html) and the project's [substitution variable test](https://github.com/Beluga-lang/Beluga/blob/820615cc4758086eb7641f62340a3ab93a689303/t/code/success/substvars/intype.bel). The package run supplies the evidence. This was one assigned agent with shared repository history and prior coordination messages, no other trial drafts or future integration source. No separate model metadata or numerical resource budget was supplied.
