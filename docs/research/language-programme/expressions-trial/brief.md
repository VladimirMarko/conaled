# Should authors write proof functions in this language?

The user wants to define models, interpretations and preservation,
including new kinds of mathematics, through a small general language
where possible. Assess whether this typed expression trial advances that
goal. Should we develop the surface, change the library, try a different
contract, or stay with ordinary Lean? No core feature or new trust
boundary has been adopted. Compare capability, setup, ongoing author
effort and assurance separately.

## Frozen candidate

Use the contents of local snapshot `f9bb8b67f80e40b301abdbfcd0a850df9ee33ce4` on `adf7a31a5cdbafa0d67fb46b1c161c64960fe15c`.
The relevant files are scripts/forms.py, Examples/ExpressionLibrary.lean
and experiments/expressions/finite.forms. The first finite client checked
in a private prototype. The host mathematical ingredients were tried
separately in Lean. No expression solution for enclosure is supplied.
For controls consult Applications/Intervals/Arithmetic.lean,
Examples/PathControls.lean and the prior shared-path trial.

Work from the repository root in the project shell. The library is
already built. Put all scratch files in the assigned private directory.

```bash
python3 scripts/forms.py check experiments/expressions/finite.forms
python3 scripts/forms.py emit "$work/new.forms" > "$work/New.lean"
python3 scripts/forms.py replay "$work/new.forms" "$work/New.lean"
```

* A file is a sequence of parenthesized forms. Words begin with an
  ASCII letter followed by ASCII letters or digits. No comments,
  shadowing, forward references or implicit declaration arguments.
* `(use name ...)` makes names in SquareKit.Author available.
  See the library for signatures. `check` prints types of imports,
  elaborated definitions and axiom dependencies through Lean.
* `(def name ((x A) (y B)) C body)` defines a function. Use `()`
  for no parameters. Use `prove` instead of `def` for a theorem.
  Types and proofs are expressions. Write `(f x y)` for application,
  `(fn ((x A)) body)` for a lambda, `(all ((x A)) B)` for a
  dependent function type or quantifier. Partial application is allowed.
  The word `compute` as a whole proof with no parameters requests
  Lean's `by decide +kernel`. There is no automatic proof search.
* `emit` only translates. `check` submits the generated declarations
  to Lean. `replay` first compares with an existing output file.

## Independent questions

1. Finite author. Change the common suffix to interpret start by two
   steps from start, retaining the rest. Define that transformation
   using the available maps. Predict the effect on both exact results,
   parity, and the staged argument. Try the old claims and repair them.
   Remove the parameter-list convenience on one definition using
   `all` and `fn`. Can you check that both versions agree? Compare
   author work and dependencies with direct Lean.
2. Enclosure author. Write a new file. Construct the two arithmetic
   programs x + -x and literal zero. Define a reusable proof function
   from pointwise agreement of two programs to enclosure of a common
   answer by **both** compiled boxes for every related box and point.
   Apply it to the two programs. Establish both outputs on the unit
   box and reject their equality. Preserve a checked proof of their
   inequality. No importing a completed comparison, adding host
   declarations or enumerating points. Save your file as enclosure.forms.
   Identify what belongs in the language or library and compare with
   direct Lean.
3. Trust and alternatives. Probe variable scope, translation and
   replay with small harmless examples. What do acceptance, printed
   types, proof dependencies and exact replay establish or leave open?
   Contrast the smallest viable alternative and identify risks to
   clients. No invasive tests or changes to shared files.

Save a concise initial report.md in your assigned directory suitable
for publication. State recommendation, strongest case for retaining
the design, shortcomings and smallest discriminating next test. Record
prior exposure, methods and limits. Include commands, assumptions,
important failures and repairs, author edits and new host code, costs
and any special inference used. Cite primary sources for external
claims. Keep inputs and output logs for independent replay. Distinguish
checks from predictions. Work independently. Do not inspect other
reports, contact other sessions, edit the checkout, run shared builds,
adjust budgets or change the tracker. Use the existing library and
ordinary small isolated commands only. This is a design investigation
separate from implementation acceptance.
