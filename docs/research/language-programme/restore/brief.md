# Recovering a handler via extension and restoration

Assess #1078 in the #900 programme. Can authors build a reusable method
that turns a request on models satisfying equations into an unrestricted
handler, and recover typed code by the existing compiler? The language
should allow user-defined meanings of model and preservation. Avoid
privileged compiler magic. Keep direct compilation, explicit choices,
source law and independent mathematical checks available.

Inspect commit 79aac3a48913ec51d35807fa87203127dd248ca3 only, especially
docs/research/language-programme/{rules.md,inverse.md,relative/README.md},
experiments/expressions/rules/{lib.forms,Derive.lean}, the existing
capability compiler, SquareKit/FirstOrderRelative.lean and the issue.
Ignore other pending work. In the existing trial adjoining a fresh unit
and restoring it to the point handles two unit laws. The candidate
pattern extends each algebra to a lawful one, lifts maps, runs the
request and restores the result. It may require different conditions
on unrestricted maps and on restoration at already lawful models.

As a possible discriminator, test an involutive unary operation, for
example a tag implemented by flipping a bit next to a stored value.
Other laws or presentations may be better. The design is open. Preserve
the seed, arbitrary scoped body, binary operation and external operations.
Separate exact syntax from agreement, execution from discovery and source
proofs from host assumptions. Include a case that challenges necessity.
The goal is useful mathematical leverage in author libraries.

Three independent perspectives will examine the proposal.

* Contract investigates sufficient assumptions, redundancy, failure of
  candidate weakenings, and how maps interact with the arbitrary body.
* Author investigates what ordinary source can express and prove, which
  obligations remain with the host and how to test a new author's work.
* Alternatives compares other mathematical presentations and direct
  recovery. Seek a concrete rival and a small discriminating example,
  including cases where the method loses information or costs too much.

Read only, no builds or outside access. Use source locations and explicit
reasoning. Each assessor writes only their own contract.md, author.md or
alternatives.md beside this brief. Keep the reports independent, record
prior exposure, assumptions and limits, and propose testable next steps.
