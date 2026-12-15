# Selecting arguments to omit

For #1040 under #900, how can a library author make repeated
applications shorter while retaining control over the exact proof?
The user wants powerful, inspectable facilities and a small semantic
core. No new semantic rule or syntax has been selected. The ordinary
compiler must remain independently usable.

Review 9ad835871baf2a999bcce34b13363c51c1f4c585, especially
scripts/forms.py, experiments/expressions/reuse and
docs/research/language-programme/reuse/README.md. Use that tree only.
The earlier trial found legal arguments different from the selected
ones. Compare explicit source, a conventional wrapper and individual
guess positions on cancellation, the changed proof and recover.
Assess the cost of defining, using and repairing a resource, including
one unfamiliar operation and a fresh client after freezing the mechanism.

One candidate is a separate, optional table of first-order abbreviations.
Each entry gives its own name, a resolved global operation and an ordered
vector of explicit role names or holes. A use supplies the explicit terms
labelled by role. Check coverage and order, then print a draft for the
existing inference trial. No binders are introduced. A reference chosen
by the user may require exact agreement even when Lean accepts the result.
The table could reduce repeated hints and identify where to explain repairs.
It could also complicate reading and diagnostics. The decision is open.

* Semantics assesses scope, dependency, the difference between exact and
  convertible results and what can be checked independently. Give attacks
  against concrete uses and explain the strongest justified contract.
* Author assesses costs and readability from a library consumer's point of
  view. Propose a discriminating comparison and criteria for the fresh
  client. Leave the concrete held-out solution to a later trial.
* Alternatives considers wrappers, implicit interfaces, different locations
  for inference and other language designs. Identify a viable competing
  mechanism and where the implementation and checking work falls.

These perspectives separate unintended meaning changes, author friction
and opportunity cost. Read-only source inspection, no builds, changes to
the design, delegation, tracker actions or contact with other sessions.
Follow the design challenge report criteria. Save standalone concise
initial assessments in semantics.md, author.md and alternatives.md
respectively beside the brief. Record prior exposure, assumptions and
the limits of inspection. Keep drafts independent.
