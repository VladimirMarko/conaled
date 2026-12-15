# Is this enough to build a language?

[The first decision](decision.md) identified a small initial interface.
The next decision is whether that interface should be offered to
language builders, and what to add in the library, tools or core.
Preserve alternative interpretations, visible proofs, an independently
usable ordinary route and the ability to build a language whose
operations are new to the host. A task-specific success or failure
cannot settle general expressiveness.

The experiment uses dcf1aa82b4ee92a67a595fc6f17e5eb01cc59177 and the
frozen starter supplied in each workspace. Read boundary.md and
request.md there. Work only in the assigned workspace and keep
results private until all independent assessments are sealed.
Record prior exposure including earlier session messages. Use the same
rules for help and for library availability on both surfaces.

Three independent assessments

1. Contract and foundations. Test the candidate through a private,
   ordinary Lean construction. What can be proved about the operations
   and the selected installation? What must be stipulated? Record the
   proof and executable tests as evidence. Attempt a strong contract,
   with no assumptions special to the chosen example.
2. Implementation and use. Test the candidate through a private
   project construction. Which choices can the author make through
   ordinary definitions, applications and local proofs? Count ordinary
   Lean providers and imported declarations separately. Include the
   executable evidence and example attempts.
3. Alternatives and generality. Analyze the requested problem from
   another mathematical or implementation perspective. What simpler
   solution could serve the stated goal? Try to falsify the design
   with a plausible alternative or a counterexample. Separate
   representation, mathematical and interface limitations.

Use disjoint private files. No modifications to the target library
or tools, tracker work, contact with other participants or further
delegation. Each report should give evidence for and against
retaining the design, the strongest concern, the smallest correction,
a discriminating test and unresolved limits. Keep any isolated
probe with its report. Describe unsuccessful attempts and assistance
separately. Do not read other solutions or change the specification.
A further request follows only after initial evidence is sealed.
