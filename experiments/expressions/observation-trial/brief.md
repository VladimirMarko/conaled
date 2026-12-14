# Can authors change the observation without new library support?

Design challenge for #974 in programme #900. Baseline
`b4266afd026bb4c645407ed81a58d3c2d68d940c` includes #971 and #972.
Both prerequisites are complete. Later changes to the checkout are
outside this comparison. The decision is whether to keep the existing
expression interface for changing meanings of generated programs,
extend its library or keep such work in Lean. We want an author to
invent observations and evidence. No new semantic primitive, syntax
or default migration has been selected.

Three independent perspectives cover the mathematical contract, a
direct Lean implementation and an implementation using author
expressions. The setter chooses one previously undisclosed task after
the protocol is frozen. Neither author sees the setter's reference,
the other arm or earlier attempts by other agents. Preserve individual
reports before discussion. Shared examples, agent configurations and
prior exposure limit conclusions.

## Shared materials and permitted work

Use the assigned private directory and the read-only baseline supplied
by the coordinator. The baseline contains `Expanded.forms` (author trial
plus extension), its unchanged translation `Expanded.lean` and
`Contract.lean`. Both arms may inspect the original
`scripts/forms.py`, `Examples/ExpressionLibrary.lean`,
`Examples/QueueLibrary.lean` and their imported definitions. The
histories, scoped and observation reports are public background.
Use the pinned tree for those sources. Follow AGENTS and repository
guidance. No reading other private directories, outside searches,
rebuilds, checkout edits, tracker changes or contact with other
participants. Run small local checks with the project shell, existing
imports and normal limits. No new exports, imports in submissions,
options, admissions, custom elaborators, unverified execution in proofs
or edits to the baseline. No additional delegation. No repair tips.
The coordinator can fix trial infrastructure problems and clarify
the specification equally for both arms. Record any such intervention.

## Two stages

Each author first submits a successful practice answer. The change is
released to both only after both practice answers pass the common
checks. Keep both versions. One author uses Lean for both stages,
the other uses the frozen expression reader for both. Both use the
same program class, observations and proof goals. Each change may
edit the author's own answer freely. Keep attempts, including
unsuccessful ones. A failure to establish a practice baseline stops
the held-out comparison. Preserve the reason and do not substitute
a coordinator solution.

Append the following four definitions and one proof to the baseline.
Use the bare names in the expression language. In direct Lean use
the prefix `user_` on all five names in namespace `AuthorText`.
Additional helpers are allowed and charged to the author. Either
arm may inspect the full common contract and replay its own work.

* `privateUpdate` and `publicUpdate` have type `Word → Word`.
  They implement the specified update at every incoming word,
  including empty. Words are lists of bits, oldest first. False
  (red) is private and true (blue) is public.
* `firstWord` and `secondWord` are concrete words of the author's
  choice. Deleting private events must give equal lists. Interpreting
  events left to right by the two new updates from the empty word
  must give different lists. Each word can be read as a successful
  history ending in the same bit. The checker tests the distinction
  independently.
* `respect` proves exactly the proposition obtained by unfolding
  `ChangeTrial.Wanted privateUpdate publicUpdate` in the common
  contract. The checker imports after the submission, so write the
  statement explicitly. The order of arguments matters. The closure
  assumptions concern an arbitrary relation on words. No change to
  the quantification over answers, choice, failure, generated programs
  or continuations. Keep the proof inspectable.

**Practice.** Append blue for a private event. Append red for a
public event. Preserve the entire incoming word. This is a swap of
the recorded colors. The held-out change replaces both update
specifications. Its operational statement is the only extra task
information released to the authors.

## Replay and evaluation

Use `practice.lean` and `change.lean` in the Lean arm. These are
suffixes appended verbatim after the baseline including its closing
namespace. Reopen the namespace and use ordinary Lean code. Use
`practice.forms` and `change.forms` in the expression arm. These are
suffixes appended to the author input before running `forms.py emit`.
The same output module name is used in isolated directories.
Run the supplied `check` script in the project shell as described in
the handoff. It checks the actual assembled declarations and public
contract. The coordinator separately checks update equality at all
inputs against reference functions. Equivalent definitions may need
a separate proof by the coordinator. Report this cost separately. If
a counterexample exists or equivalence cannot be established, that
submission does not pass. The coordinator will also replay the
original controls and check the complete proof dependency audit.
The expression translator is still a trust boundary for what a text
says. Read the actual submitted names and their resolved meanings.

Each participant records inputs and exposure, elapsed UTC times per
stage, all attempts and diagnostic repairs, assistance, expansion of
the library if needed, proof cases and any unavailable measurements.
Keep first and corrected sources. Stop a failed approach with an
identified obstruction when no new evidence suggests progress.
Do not count a previous example or exposed author as held out.
The coordinator counts declarations, changed lines, source bytes
and checks separately, and measures one cold process replay for each
answer on the same machine. Distinguish setup from editing and
translation from Lean checking. No general performance or human
productivity result follows.

Each perspective supplies a short publishable report with a
recommendation, strongest evidence for retaining each route,
counterevidence, observed limits, what was only proposed, missing
evidence and the smallest discriminating next test. The coordinator
will preserve initial reports, cross-check their decisive claims
and separate setup, author work and independent evidence. Approval
requires the same class and exact observation, no setting-specific
export, no weakening and a checked separation. A failed arm is
evidence about this task under these conditions.
