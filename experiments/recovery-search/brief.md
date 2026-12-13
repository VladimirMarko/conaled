# Should authors write finite proof recipes?

Freeze Discovery.lean with the Lean pins at c5b7793e0e0175778348b154fde51bd52ac03428.
An author describes a desired observation and available constructions.
A finite rule inventory offers editable expressions. A depth bound
limits discovery. The proposal keeps this language in a library and
uses a separate Lean process to check the result. Its competing baseline
is a direct proof with the best existing helper. The goal is less total
author work or a useful new capability while keeping obligations visible.
No syntax, backend or adoption decision has been made.

Three independent investigations test author costs on a new construction,
the boundary between logical and printed evidence, and an alternative
using host elaboration. Respect the assigned lens. Check a concrete
claim and retain both a direct control and a failure or limitation.
State what is supplied, inferred and checked, how a change affects the
input and what you would test next. Count setup and recurring effort.
Distinguish measured observations from predictions. Note any prior
exposure. The reference engine is shared. Do not read other drafts or
coordinate conclusions.

Work in your private trial directory only. Use the existing pinned
environment, Lean with -EhasSorry and applicable repository guidance.
Keep your initial concise report as report.md with relative paths and
no private workspace references. Leave a self-contained Trial.lean for
any Lean experiments, importing Discovery if needed. Keep logs outside
the report. No admissions, budget changes, alteration of shared build
artifacts, tracker operations or publication. The coordinator will
replay the evidence, reconcile findings and handle acceptance.
