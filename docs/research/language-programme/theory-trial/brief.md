# Can an author change a language and its meanings in a file?

For [#924](https://github.com/VladimirMarko/conaled/issues/924) assess
whether the file interface deserves another iteration and what, if
anything, belongs in a language core. The owner wants users to invent
languages, models, preservation and meanings. He wants inspectable
evidence and a general core. A first bounded application is acceptable.
Lean remains the proof host. Syntax and adoption are open.

The candidate uses first-order terms and tables because finite local
conditions admit explicit checking. The proposed comparison observes
values through author-supplied labels. Binding, context operations and
stack compilation come from the library.

Use base `75473bc8c787cb88b35ccbb9ccdcf363cf57931d`. The initial
unpublished source snapshot is `236a2e73070a8c0c062e17ee440e8c60c42f4490`.
Inspect the frozen `docs/research/language-programme/theory-files.md`,
`experiments/theory-files/signals.theory`, `scripts/Theory.lean`,
`Examples/{FiniteTheory,TheorySource,TheoryReplay}.lean` and
`SquareKit/FirstOrderComparison.lean` as useful. The signals file runs
and a composed positive proof and strict refutation replay in separate
Lean files. Try an independent change. Preserve the requested observation,
legality of dependent choices, substitution under binding and distinction
between concrete results and quantified claims.

## Questions

* The author tests what can change without a host edit. Before coding
  choose another domain and record an intended example and observation.
  Supply a new file in that domain. Try a new operation with at least
  two interpretations, a weaker observation, a distinguishing client
  under a stronger one and a dependent choice. Run the frozen command
  and replay emitted evidence. Preserve the first obstruction before
  any adaptation.
* The contract investigator examines what the evidence actually says.
  Test a tempting stronger reading with a concrete experiment. Inspect
  constructors and clients before proposing additional laws. Distinguish
  missing assumptions from missing derivations.
* The alternative investigator examines whether a different representation
  can preserve the same observations with less commitment or effort.
  Give a discriminating small control. Look beyond local precedent as
  useful. Separate existing checked capabilities from proposals.

Each investigator works in a private directory. Use the project shell,
the prebuilt modules and the frozen script from the checkout. Save any
scratch clients, failures and report in your own directory. No checkout
edits, rebuilding shared artifacts, publication, tracker writes or
coordination. No exposure to other reports before initial findings.
The author saves `intent.md` before `extension.theory`. Each supplies
`report.md` with evidence and commands that can be understood without
scratch paths. Limit individual runs to reasonable resources and preserve
failure evidence. Do not conceal a limitation by changing the target.

Give a recommendation, strongest evidence for retention, concerns with
consequences, smallest correction or alternative, and remaining tests.
Distinguish checked results, risks and gaps. Cite primary sources with
hypotheses for external claims. Record exposure and limitations, attempts,
repairs and any observed cost. Configuration, complete independence,
token attribution and general productivity gains cannot be inferred
from success. Write for a library reader using relative paths and plain
explanations.
