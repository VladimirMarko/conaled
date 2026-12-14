# Can the author define the language and the observations?

Design investigation #969 for #900 at commit
`f7d88375780f5ffea80de64e159d4041ee9c7480`.
Use the pinned tree. Current uncommitted work on preparing files for
#950 is outside this investigation. Do not inspect other trial drafts.

Vladimir wants authors to invent new kinds of language, interpretation,
model and preservation. Keep a small, explainable semantics where
possible. Library definitions, optional implementation aids and the
language specification are distinct. An ambitious first implementation
and multiple languages are permissible. No core feature, syntax, backend
or performance hint is required. A longer-term aim is to use or extend
the categorical compiler. Emitting Lean through it has low priority.

## One task for the comparison

An author wants a little language of finite experiments. They want to
sequence experiments, choose between alternatives and observe events.
Some events are private. One meaning should record possible histories
and another should hide those events. Let the author specify how a
bound result is used later. Ask them to establish the relation between
the meanings on a class of programs and give a pair of distinct
histories that the hidden observation cannot distinguish. Scope
failure, multiplicity, order, dependence and binding explicitly.
Consider how one could later change the observation without rebuilding
the implementation. Challenge this task itself if it conceals the
original design problem. Preserve a discriminating example.

The candidate is ordinary functions in the typed expression experiment
with generic library exports. A competing route uses an explicit
description of syntax, binding and interpretation. Direct Lean and
specialized readers are controls. Consider alternatives beyond these.
Which boundaries are both necessary and feasible? Where would the
author have to ask the implementer for a new export? Distinguish
describing a language from selecting an existing program or model.

## Evidence and perspectives

Start with docs/research/language-resources.md and
docs/research/language-programme/README.md. Relevant controls include
expressions, assignments, carriers, tables, binding, interaction and
exchange. Read the actual source where it bears on your recommendation,
including scripts/forms.py, Examples/ExpressionLibrary.lean and
experiments/expressions. Look outside the current open issue queue.
Consult the earlier setting and interpretation work, compilers and
other consumers. Check the planning guidance in docs/language-direction.md.

* Contract. What do we need to quantify over and preserve? Which laws
  are derivable, which require evidence, and what is hidden by encoding
  or host binding? Give a separating example or a small checked test.
* Author. Trace actual construction and reuse in each viable approach.
  Identify the first obstruction, distinguish setup from editing,
  propose measurable author work and a genuinely fresh change.
* Alternatives. Seek serious alternatives beyond the current examples.
  Assess the costs of changing the representation or semantics,
  independent checking and what could compile. Compare on the same task.

## Procedure and output

Use the assigned private directory. No shared changes, builds, tracker
actions, contacts, further delegation or changes to resource settings.
Reading, history, primary literature and small isolated checks in the
project shell with existing imports are fine. Write only to your own
directory. Record version, exposure, actions, and unavailable settings.
Save a concise publishable report.md. Include a recommendation and the
strongest case for retaining the candidate, contrary evidence, smallest
useful alternative, missing evidence, scope and a discriminating next
test. Give source paths and state exact hypotheses. Cite primary sources
for external claims. Separate executed checks and proofs from sketches.
This is a design assessment. Save independent initial reports before
any cross-discussion. No trial of fresh authors has occurred on this task.
