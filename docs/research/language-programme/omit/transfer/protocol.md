# Transfer protocol

Use only the ordinary compiler, existing assistance, the frozen entry
table and this interface. Work in a new directory. Take a new signature
and an intended proof outline, including a choice between two witnesses.
Write the ordinary proof first. Keep this reference separate from
inference. Add one local pattern and use an existing pattern. Compare
individual guesses, positional and labelled versions. Use the same
statement, names, order and explicit witnesses. Make one deliberate
local witness edit against the old reference and repair the disagreement.

* Place `(omit alias global guess role ...)` after global becomes visible.
  Each slot is either `guess` or a distinct role. Patterns are separate
  from term names. The optional frontend reserves via and pos.
* In a proof body, supply all roles in order with `(via alias (role term) ...)`
  or `(pos alias term ...)`. Bindings and types stay unchanged.
  Ordinary applications may mark individual `guess` arguments.
* `python3 omit.py source` prints the draft. Add `--check draft` to
  validate an independently written draft. Add `--offer NEW_DIRECTORY`
  to inspect choices and run both builds. Include `--reference ordinary`
  to require exact names and ordered entries. Look at expanded.forms.

Keep attempts, repairs, errors and a brief reader assessment. Allow up
to six complete offers, with drafts unrestricted. No mechanism edits
or coaching after the problem is seen. A failed offer counts. Compare
normalized bytes and identifier counts including setup, with and without
the previously available entry. Record reference costs separately. Require
exact choices after repair. Recommend broader use only if setup pays back
across clients or actionable diagnostics justify the extra notation.
