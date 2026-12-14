# Expression author practice

On 2026-12-14 UTC the first clock reading during orientation was 13:34:26.
I inspected the shared brief, project guidance, the three prescribed
research notes, both published implementations and the comparison at
`414c2f899b238a3c910224db5aa8e1f6cad5ba9f` (Lean 4.35.0). I had no
prior involvement in this edit trial. Inherited coordination messages
concerned other work. I received no additional help or advance change
request, saw no other submission and had no interruptions.

The sole practice run started at 13:34:44 and finished at 13:34:46 UTC.
From the root with `work` set to the assigned absolute directory, I ran

```bash
direnv exec . bash -c 'lake env bash "$1/check" forms "$1" practice' _ "$work"
```

The checker reported `Compiled forms practice`. Both the supplied and
saved copies matched the published `experiments/expressions/documents/author/edit.forms`
byte for byte (155 lines, 8,953 bytes). The saved `practice/emit.log` was
empty. `practice/Authored.log` contained 13 unused binder warnings.
Lean checked `user_built` without axioms, `user_simulation` using
`propext`, and `user_verified` and `user_checked` using `propext` and
`Quot.sound`. No author edits or additional compilation occurred.

## Why the example works

In `edit.forms` lines 6–35, `trial` applies five possible handlers through
the `Edit` type. Its `built` witness supplies the derivation for every
predicate closed under the constructors. That witness makes induction
available for this program. Lines 37–67 define `act`, used as
`direct = act Word snoc` and as `act Row push` starting at the two
identity rows for `plan`. Each row retains an original field and a literal
suffix. `lookup` reads that field and appends the suffix.

Lines 69–110 prove `Good` on **every** intermediate plan and document.
`cell` uses append associativity for one bit. Skip and copy commute
with decoding by evaluation, splitting the copy source into its two
cases. Sequence needs the second proof on the first resulting plan.
Scope keeps the incoming heading and projects the body equality from
the inner proof. Applying the generation witness gives `simulation`.
Empty suffixes decode to the inputs, yielding `correct`. Lines 112–148
project each origin, emit its suffix, pair the typed terms and compose
the lowering proof with `execution` from `Examples/WordLibrary.lean`.
Thus `verified` covers every generated edit, document and typed tail.

The inner sequence appends 1 to the heading and copies it to the body.
Only then does scope restore the heading. The final append puts 0 on
the body. Both rows originate in the heading, with suffixes [] and
[1,0]. For heading h and body b the result is (h, h ++ [1,0]).
Lines 150–155 check ([0],[1]) gives ([0],[0,1,0]) with extra word [1]
preserved. To print both runs and check the independent comparison use

```bash
direnv exec . bash experiments/expressions/documents/author/replay.sh
```

I inspected that replay and its `ExamplesCheck.lean` client, including
`example_all` and the wrong-copy control. Practice compiled only the
authored project. A wrong copy can agree on ([],[1]) and disagree on
([],[]), so the selected tree and the all-input equation still need
independent checking.
Practice report saved at 13:35:15 UTC.
