# Should typed library data replace the fixed table reader?

For #900, test whether an author can construct a model and an
interpretation and tell what changed. The user wants a small core,
extensible via library definitions. Keep raw file entry, definition
of new settings, author effort, and checked evidence distinct.
Would you continue the typed surface for data, the row format, both
or neither? What new limitations are consequences of the library,
the source grammar or the mathematics?

Use the local snapshot `cf63d77f9c3cfd51911d869386ebf8267f8becd1` based on `1fdfa43d773a36588c39e23dfea67ac09f55a473`. Existing builds in the
project shell are ready. In experiments/expressions the two starting
files implement a four-cycle with start at 0 and step sending each
point to its successor cyclically. Both interpret start by two steps
from start. The typed file also contains a second path. The row file
also contains an identity table. They use the start and step vocabulary.
Existing checks demonstrate the baseline outputs. The generality of the
interface, error handling on new data and editing cost remain open.

## Shared task for the two authors

Use only your assigned interface. Keep the original vocabulary. Use
a new cycle 0 → 3 → 1 → 2 → 0 with start at 1. Define an interpretation
F mapping start to one step from start and step to two steps on its
argument. Use G mapping start to two steps from start and step to one
step, as in the original two-step suffix. Evaluate the translated
source start first with F then G and also first with G then F. Predict
both results before running. Keep one claim for each order. Preserve
the selected operation images, run both orders and check the evidence
in Lean. Try a bad arity or an out-of-range result and record recovery.

* Typed author. Start from cycle.forms. Read the library in
  Examples/ExpressionLibrary.lean and grammar in
  docs/research/language-programme/expressions-trial/brief.md.
  Use `python3 scripts/forms.py check "$work/new.forms"`, then
  `emit` redirecting to a file and `replay` with both file paths.
  Build your model, images and proof in the file. Count in particular
  duplicated terms and proof input. Save the final source as new.forms.
* Row author. Start from cycle.maps. Read Examples/InterpretationFile.lean
  and docs/research/language-programme/translations.md. Keep the
  existing second model. Use
  `lake env lean --run scripts/Interpret.lean "$work/fg.maps" run begin cycle 0 0`.
  Change run to emit, redirect to Lean and check with
  `lake env lean -EhasSorry -j1 "$work/Result.lean"`.
  Use fg.maps and gf.maps. If separate files are needed, count edits to
  both. Record how you enforce an independent expectation.
* Contract and alternatives. Inspect both clients. What ensures every
  entry is present, the intended arity is used and no default or coercion
  affects the result? Probe one plausible malformed input and one
  well-typed change. Compare with a smaller or more general library
  alternative and assess what the client proofs really establish.

## Record

Keep your predictions, input versions, commands, diagnostics and results
under your assigned work directory. Measure setup separately from this
edit. Count source and replay sizes, declarations, author edits and new
host code. Note any inferences or assumptions. Record observation and
limits of any timings. Check exit status. Save a concise publishable
report.md including enough to reproduce the work, a recommendation,
strongest case to keep the design, counterevidence, smallest alternative
and discriminating next test. Give prior exposure and validation limits.
Use primary sources for external claims and separate checks from proposals.

Work independently. No other scratch access, checkout edits, shared
builds, resource changes, new host declarations, tracker updates or
contact with others. Use only the supplied library and small isolated
checks. This is a design investigation separate from acceptance review.
