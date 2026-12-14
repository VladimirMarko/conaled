# Write the tree once

The [original document](../../../experiments/expressions/documents/author/edit.forms)
uses a function to describe an edit at any choice of operations. The author
then spells out its construction again to prove that it belongs to the language.
For the same [style problem](styles.md) the author also repeats the construction
including both stamps. Can we keep the proof visible and eliminate this repetition?

**Use ordinary constructors that return a program with its proof** when
the language is reused and the shape of the next program is open. If the
shape is known, factor out a function and its theorem. For one small
program the original explicit witness costs less than either setup.
Keep a source expansion experiment for authors who already have a large
body of ordinary programs. These trials provide no reason to add a
primitive to the reader.

## What an author supplies

In both grammars the author chooses the carrier, predicate, operations
and interpretations. In each experiment we replace just the example and
its membership proof, retaining the surrounding definitions. The style observation proof also uses the new stamp witness when available.
For instance the [packed document](../../../experiments/expressions/documents/once/doc/example.forms)
is written as

```text
(def example () Accepted (safeSeq (safeScope (safeSeq (safeAdd red blue) (safeCopy red))) (safeAdd blue red)))
(def trial () Edit (take example))
(prove built () (Generated trial) (ok example))
```

[Four host exports](../../../Examples/EvidenceLibrary.lean) expose
a subtype and its introduction and projections for carriers in
`Type 1`. Each language supplies five [introduction
rules](../../../experiments/expressions/documents/once/doc/rules.forms)
and [packages their conclusions](../../../experiments/expressions/documents/once/doc/pack.forms).
The sequence wrapper projects both children and their evidence.
The author names the sequence and scope proofs explicitly. Lean can
extract nested proofs into auxiliary declarations, and even explicit
argument printing can leave an ellipsis. The replay turns on proof
printing and checks for the selected rule and both child projections. This
works with ordinary higher-order application. The reader gains no
concept of generation. Genericity here is limited to this universe,
and the wrappers are specific to the chosen rules. We prepared
repetitive declarations using Python templates and charge the complete
definitions. This is a comparison of artifacts, with no timing of human work.

The alternative [optional expander](../../../experiments/expressions/documents/once/intro.py)
takes a [plan](../../../experiments/expressions/documents/once/doc/plan)
and closed, ordered [definitions](../../../experiments/expressions/documents/once/doc/program.forms).
Each rule names the constructor, the introduction lemma and the positions
requiring child evidence. An atom position passes its argument through
without proof search. Each lemma takes the original arguments followed
by the child proofs, in order. Earlier definitions have named proofs.
The result is editable ordinary source. For example, given `trial` and
its proof, a second use needs just

```text
(def repeated () Edit (seq trial trial))
```

The expander retains the declaration and emits

```text
(prove repeatedProof () (Generated repeated) (seqIntro trial trial trialProof trialProof))
```

It performs no import lookup or typing. Compose its output with the
ordinary definitions and let the reader and Lean check them. The
[other plan](../../../experiments/expressions/documents/once/doc/choice)
chooses an alias for the scope proof. The proof term printed for
`trialProof` changes from `user_scopeIntro` to `user_otherIntro`.
The proposition is identical. Record this choice before proof
irrelevance makes equality of the proofs an ineffective diagnostic.
A [higher-order application](../../../experiments/expressions/documents/once/doc/unsupported.forms)
falls outside the supported grammar. It has a short
[explicit proof](../../../experiments/expressions/documents/once/doc/fallback.forms)
using the same scope lemma.

## Independent checks

* The [document check](../../../experiments/expressions/documents/once/doc/Intent.lean)
  recovers the original tree, proves equality at the polymorphic type
  and runs the compiled term on all documents and stack tails. The
  [style check](../../../experiments/expressions/documents/once/style/Intent.lean)
  adds equality at every interpretation to the existing independent
  tree and two-machine comparisons.
* Both new routes handle [sharing, a changed child and removal of a
  scope](../../../experiments/expressions/documents/once/doc/Check.lean).
  Every tree passes its own membership test. Asking Lean to identify
  the flattened tree with the original fails. Generation alone cannot
  recover the user's intention. A typed translation alone cannot
  establish that it translated the intended input.
* [Controls](../../../experiments/expressions/documents/once/controls.sh)
  reject an old translation of a changed proof, an unavailable name,
  application of the copy proof to an edit and the false tree equation.
  A changed implementation behind an unchanged import can pass
  name and type checks. Use the pinned sources, inspect the printed
  terms and repeat the independent checks. The reader and expander
  remain unverified. Execution also relies on the Lean runtime.

This narrows the lesson from [#860](../author-defined-interpretations.md)
and [#869](inference.md). Here the author already selected the rules
and the syntax determines every recursive proof obligation. No search
over mathematical arguments occurs. Unlike [#975](readback.md), the
program is available from the start. No inference from its final value
could generally reconstruct the original sharing.

## Costs

Compare four ways to write the program and its witness. The
[document template](../../../experiments/expressions/documents/once/doc/template.forms)
and [style template](../../../experiments/expressions/documents/once/style/template.forms)
vary only the bits. The others can accommodate a new tree shape without
a new template. Count bytes of setup per grammar, then of the definitions
and witnesses for one, eight and 32 named examples. A script changes
names and alternates all literal bits, producing **two** distinct
programs per grammar across the repetitions. This measures textual
repetition. It gives no estimate of time saved by programmers.

| Grammar | Route | Setup | One | Eight | 32 |
| --- | --- | ---: | ---: | ---: | ---: |
| Document | Explicit | 0 | 548 | 4396 | 17738 |
| | Template | 799 | 103 | 824 | 3362 |
| | Packed | 2784 | 200 | 1604 | 6548 |
| | Expansion | 2001 | 112 | 900 | 3666 |
| Style | Explicit | 0 | 466 | 3708 | 14898 |
| | Template | 533 | 95 | 752 | 3074 |
| | Packed | 2548 | 184 | 1468 | 6004 |
| | Expansion | 1785 | 66 | 524 | 2118 |

Add setup once to each column. For example eight documents cost
1623 bytes with a template, 4388 packed and 2901 with expansion.
The packed route also adds nine lines to the host library and one
import. The expansion route adds a 90-line tool plus CLI tests.
Count the plan with its grammar. Exclude shared syntax, surrounding
clients and the replay harness. The isolated measurement gives the
automatic proof its generated name. Full replay adds a one-line alias
for the old client. The packed author uses three lines in both grammars.
The other examples can choose their own names and earlier definitions.

The [measurement](../../../experiments/expressions/documents/once/measure.py)
also counts the full program layer after expansion, including its common
syntax prefix, and emitted Lean, including the source bytes stored as hex.
Times are one local sample per case in milliseconds with dependencies
already built. Each case runs a new Lean process, checks the emitted file
and prints terms and dependencies. Preparation includes expansion, writing
and translation. These runs omit the later model and proof clients, which
the full replay checks separately. Do not infer a speed ranking.

| Grammar | Copies | Route | Expanded bytes | Lean bytes | Prepare | Check |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| Document | 1 | Explicit | 1805 | 9227 | 28 | 1180 |
| Document | 1 | Template | 2159 | 10494 | 24 | 1159 |
| Document | 1 | Packed | 4241 | 19859 | 25 | 1184 |
| Document | 1 | Expansion | 3460 | 16289 | 59 | 1193 |
| Document | 32 | Explicit | 18995 | 93089 | 33 | 1527 |
| Document | 32 | Template | 5418 | 29070 | 22 | 1301 |
| Document | 32 | Packed | 10589 | 52414 | 24 | 1424 |
| Document | 32 | Expansion | 15105 | 78215 | 49 | 1562 |
| Style | 1 | Explicit | 1555 | 7676 | 24 | 1118 |
| Style | 1 | Template | 1717 | 8366 | 26 | 1104 |
| Style | 1 | Packed | 3821 | 17545 | 22 | 1169 |
| Style | 1 | Expansion | 2979 | 13545 | 45 | 1205 |
| Style | 32 | Explicit | 15987 | 70113 | 33 | 1443 |
| Style | 32 | Template | 4696 | 24366 | 33 | 1301 |
| Style | 32 | Packed | 9641 | 45043 | 25 | 1423 |
| Style | 32 | Expansion | 11211 | 51346 | 49 | 1366 |

### Changes to existing programs

For each grammar, compare `old/input.forms` against each adapted
`input.forms` under the replay directory. These are physical line
deltas with `git diff --no-index --numstat`, after expansion. They
include the library text placed in each file. Common lines in the
old witness and the new rules can match.

| Client | Template added / removed | Packed added / removed | Expanded added / removed |
| --- | ---: | ---: | ---: |
| Document | 7 / 6 | 59 / 9 | 42 / 9 |
| Style | 6 / 5 | 59 / 14 | 40 / 14 |

The document client after the example is unchanged. In the style
client both packed and expanded routes replace seven final lines by
one application. The old and template controls keep the explicit
stamp proof. Check the last `user_necessary` declaration in the log
to see which evidence the new client consumes.

In the shared document case, compare `packed` to `shared` and
`auto` to `plan`. Both add three examples. One changes a child,
one uses the earlier trial twice, and one removes a scope. The
packed author replaces the 194-byte example by 674 bytes, naming
the shared part and supplying three projections and their witnesses.
The expanded author adds three definitions (146 bytes). The replay
adds the one-line alternate rule and the two-line explicit fallback
in this route too. Count those separately when comparing costs.

| Replay | Added / removed | Full input bytes | Emitted Lean bytes | Proof declarations |
| --- | ---: | ---: | ---: | ---: |
| Packed | baseline | 11390 | 58240 | 24 |
| Shared packed | 11 / 1 | 11870 | 60726 | 27 |
| Expanded | baseline | 10651 | 54867 | 23 |
| Expanded with changes and fallback | 9 / 0 | 11357 | 58357 | 28 |

Each run rechecks its entire input. The repeated program reuses
both occurrences of `trialProof`. Switching the scope plan is a
one-line edit that changes two generated proofs, for the trial and
the changed child. The repeated use keeps the same text but still
depends on the changed proof. Review the changed leaf, both uses of
the selected rule, the shared references and the three tree equations.
These counts exclude the independent comparison modules.

### Rejection and repair

The replay runs five additional failing commands once. Each log
identifies one obligation. These are checks of the shared tools,
with no per-program search. Revisit the affected obligation on each
change. The counts below give the repair to review in this fixture,
without assigning a time to a person.

| Control | Cost of the failed check | Repair and next successful check |
| --- | --- | --- |
| Higher-order application | One expander invocation | Keep the 60-byte declaration and supply the 82-byte explicit proof. Check the scope tree and its membership in both plans. |
| Stale translation | One regeneration and byte comparison | Regenerate after the one-line rule choice. Review the two changed proofs. Recheck the new file. |
| Lost import | One reader pass | Restore the selected name on one line. Check the original packed translation and its use of the projection. |
| Wrong introduction | One reader and Lean run | Restore the scope rule on the trial proof line and recheck the expanded file. |
| Wrong tree | One Lean comparison against compiled modules | Compare the flat program with its own tree. Review the omitted scope in the one independent equation, even though membership still passes. |


The cost to a reviewer also differs. Check one fixed shape and theorem
for a template, or five introduction proofs and five wrappers plus two named proof applications once
per grammar for the packed version. The expanded route has the same
introduction proofs plus the plan and emitted proof at each node.
Nested anonymous applications repeat child text. A unary chain can
produce quadratic output because each node repeats its entire suffix.
Naming intermediate programs avoids this particular cost. Prefer
expansion if a future independent change to existing unwrapped
programs demonstrates lower total effort including review and replay.
No such trial is claimed here.

## Replay

From the repository root in the development shell, run

```bash
d=experiments/expressions/documents/once
bash "$d/replay.sh"
lake env python3 -B "$d/measure.py"
```

Each command prints a temporary directory. Inspect `doc/plan/proof`
and `doc/choice/proof` there in the replay directory. Each case has
`input.forms`, emitted Lean and logs with explicit arguments. The
measurement directory retains every input, translation and Lean log.
To expand just the document example, run
`python3 "$d/intro.py" "$d/doc/plan" "$d/doc/program.forms"`.
