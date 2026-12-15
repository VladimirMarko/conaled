# Authoring by observations and transitions

[Task #1109](https://github.com/VladimirMarko/conaled/issues/1109)
asks whether the #1107 author interface can carry an ambiguous
streaming parser with open replacements and local definitions.
Preserve branch choices, boundaries, empty factors, residuals,
recognition, exhaustion and selected execution. Maintain a fully
usable ordinary Lean route. A later independent trial changes policy
after the tools are frozen. Leave the particular change and hidden
inputs for that trial. Vladimir wants a small general semantics with
library-defined meanings and transparent evidence.

One candidate is a library of indexed residuals using the existing
parser and bounded witness trie interpretations. Authors supply local
combinations and a policy, replacement proofs use the existing
indexed construction laws, and a fixed small command result exposes
a projection of the typed decision with the remaining budget. Is
this expressive enough to test authoring by observations, including
memory? What evidence or restrictions are needed? Alternative
presentations, host adapters and changes to the proposal are welcome.
A different language core requires more than inconvenience.

Inspect commit 7ea99c644583ec8d11d61971c53b54927a667c94.
Start from Applications/Languages/{Parser,WitnessTrie,IndexedCompositional}.lean,
Examples/{IndexedParserComposition,ExactParserRewrites}.lean,
docs/research/construction-observation-author-trials.md and the
issue text. The five #1107 draft inputs in baseline are pinned in
manifest. They are private, unaccepted inputs. The entry type uses
two small types and a correctness field. The ordinary route need
not use that record. No particular indexed result encoding is fixed.

Use source inspection only. For each perspective supply a separate
report here. Identify a decisive test, what could change your
recommendation, existing laws and needed hypotheses, and the
limits of your evidence. Separate proposed arguments from checked
theorems. Keep the first reports independent.

* contract.md examines exact equality, memory, substitution and
  bounded observations. Which local obligations would suffice?
* author.md examines which choices belong to the author and how to
  check a new client without hiding the language in host adapters.
* alternatives.md compares the indexed route with a materially
  different representation. Which generality, observations or
  practical capabilities are lost?
