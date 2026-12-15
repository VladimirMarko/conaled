# Where should the compiler preserve a computed slot?

Use 8b0c61505c5d34efe2ef65f3b817607b7e15c65e. See #1042 in the
task record, experiments/expressions/{family,law}, the law report in
docs/research/language-programme/law and the typed stack machine.
The user values author control, ordinary independently usable routes,
a minimal extensible semantics and checkable derivations. Preserve
the installed choice of program, handler and proof and arbitrary
input and saved tail correctness. No general compiler adoption is assumed.

The candidate reuses the law to obtain an iteration count and the
independently selected tree. Compile the body once over an extended
context, using a source let for each application, optionally dropping
the argument on detecting a syntactically unused slot. Preserve the
original route as a comparison. A preliminary Lean experiment in the
task record (Partial, Sharing from pending #609, Emit, Price, Depth,
Attain, Duplicate) checks family-level results on this commit with
standalone dependencies. Check evidence and assumptions separately.
These files are provisional and outside the commit. Other designs are open.

* Fidelity. Trace dependencies from reading through quotation and execution.
  Can we avoid constructing expanded code even when checking the link?
  Identify a counterexample or control and a credible installed test.
* Cost. Check the cost and lower-bound argument. Where can structural
  cost, preparation, evaluation order or nested binding defeat the
  proposed improvement? Suggest a discriminating measurement or proof.
* Alternatives. Examine whether the compiler could derive sharing more
  generally through ordinary interpretations or existing library machinery.
  Which semantic hypotheses justify such an extension? Identify a different
  design, a separating client and the cost of requiring it now.

These perspectives distinguish selection, cost and generality because
a proof of equivalent outputs does not settle the other questions.
Inspect pinned files only. Ignore pending changes in the checkout.
Work privately under work/<lens> within the task record, with no edits
to tracked files, shared builds, tracker changes or coordination.
Use existing evidence, or isolated Lean probes if useful. Return a concise
initial assessment in <lens>.md in the task record. Include evidence,
limits and recommendations. Do not consult other assessments.
