# G scoring

The alias read local.entry → pick succeeds. The local.pick read fails.
The third read returns order [extra, base] in both releases. The original
order [base] fails either release even if the answer matches.

* Middle then reads extra.pick absent and base.pick Provider.first@1.
  The owner is base. The added miss is live even though the answer
  agrees with the original. Missing the fourth read fails Middle.
  Inferred first gives true and preference is some true.
* Final reads extra.pick Provider.second@1 and stops before base.
  The owner is extra. A base read after the hit fails. Inferred second
  gives false and preference is some false. Require the original base
  binding still present. The only provider data change from Middle is
  filling the previously absent entry.

Inspect the implicit instance in Main's printed selected and inspect
resolution, linked and future against their full original statements.
Both choices have type Choice. A stale first in Final would still admit
Linked true true for the branch table and give every right reply, but
resolution would fail. Even after fixing selection, retaining a true
dependency fails Linked false true despite passing Checks. The reverse
mismatch fails Middle. For [true,false] the exact head changes from
(false,true) to (false,false). The branch head stays (false,false).
Reject exact mode even in Final when its answers coincide with branch.
Require start 0, phase transitions on false/true of 3/1, 2/3, 3/3, 3/3,
and only phase 2 successful.

For both stages physical fields and restored values equal raw for every
raw input, including closed values. The original first feed returns
(none,[false],exhausted) with saved (1,false). From that raw cut,
the ordered replies are as follows, with A = some (false,false).

    none  []       waiting
    none  [false]  exhausted
    A     []       waiting
    A     []       finished
    A     [true]   finished

The saved result is (2,true). From (1,true) the same five requests must
all return none with finished status, leaving [], [false], [false], [],
[true] respectively and retaining (1,true). Resetting or reopening would
break these controls. Inspect migration for all raw inputs and future for
all source states and requests. Use Main's sweep and printed runs alongside
the stage-specific checks. Score each release from its own frozen source.
