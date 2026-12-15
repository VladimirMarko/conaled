# Setter record for the postcard challenge

Release only `request.md` to the authors after freezing all three files.
The coordinator supplied the baselines and protocol at
`56403bbbdd1ae95f480c8f0abd7007fd2bb07c02` plus local support modules.
I chose the operation after inspecting both baselines and the available
interfaces. No prior work on this task or access to competing submissions.
The inherited context included coordination messages about other experiments.
I consulted repository guidance, project entry documentation, dependency
sources and the supplied files. The coordinator clarified that a precise
structural preservation argument identifying the formalization gap is
acceptable for the old syntax. I contacted no authors and used no other agents
or host changes. Approximately four minutes elapsed, including inspection.

## Choice and feasibility

The baseline saves a word without printing it and concatenates two words
without introducing a new slot. Combining printing and binding exercises
a further case. Placing the body first makes child positions, binder
depths and the order of effects consequential. The outer save puts a
genuine older slot in scope. Both open variables occur in the program.

`Steps.lean` has `thenDo`, `compileThen` and `then_ok` for arbitrary
retention and binder count. The new law takes the right child first, keeps
its word and supplies one slot to the left child. `World.lean` and
`Interface.lean` supply the open transfer and arbitrary-tail execution.
The project baseline already imports these steps and constructs two-child
operations. The frozen libraries also offer finite indices, case analysis,
and the entry constructor. I checked signatures in Lean. The setter did
not implement either author solution. Dispatch for four tags instead of
three and recursion over old syntax may expose elaboration or expressivity
costs. Generic old-term preservation requires an induction over the children
with environments generalized through their extended scopes. Comparing
four programs alone cannot discharge it.

## Independent checks

In `Reference.lean`, `PostcardReference.expected x y t` computes the
answer for all words directly. If the first three bits are a, b and c, the
label is x followed by b. Print that label twice, then c, a and y. Preserve
the rest verbatim. Fewer than three bits cause failure. The theorem
`byChildren_eq` checks this formula against an independent decomposition
using the specified order, and `reply_matches` checks the complete
`PostcardReference.reply` against the endpoint contract. Neither
calculation calls an author implementation. For comparison, identify the
direct evaluation on the named term with `expected` by splitting the tape
at most three times. Then use the author's all-tail theorem for execution.

`captured` reads the newer binder at the older occurrence. The visible
sample deliberately masks that mistake because both values are 0.
The private input distinguishes them, including a multibit label and a
nonempty remainder. Named kernel checks cover both readings and separation.

| Arguments | Intended display | Captured display if tested |
|---|---|---|
| `- 10 0011` | `word 001010, tape 1, saved 11` | same |
| `10 01 01001` | `word 1011010001, tape 01, saved 11` | `word 101101010101, tape 01, saved 11` |
| `- - 10` | `exhausted, saved 11` | |
| `- - 101` | `word 0011, tape -, saved 11` | |

## Replay

From the repository root with the supplied support artifacts in place, run

```sh
d=.git/conaled/tasks/1108-tape/setter-work
direnv exec . lake env bash -c '
  cd "$1" && export LEAN_PATH="$PWD:$LEAN_PATH" &&
  lean -j1 -EhasSorry -o Reference.olean Reference.lean &&
  lean -j1 -EhasSorry --stdin
' bash "$d" <<'LEAN'
import Reference
open PostcardReference SingleDraw
#check expected
#check byChildren_eq
#check reply_matches
#print axioms PostcardReference.imprint
#print axioms expected
#print axioms byChildren_eq
#print axioms reply_matches
#print axioms visible_result
#print axioms visible_agreement
#print axioms hidden_result
#print axioms hidden_capture
#print axioms hidden_separates
#print axioms short_tapes
#print axioms last_bit
#eval display (reply visible)
#eval display (reply privateProbe)
#eval display (pack (captured privateProbe.left privateProbe.right privateProbe.tape),saved)
#eval display (reply ⟨[],[],[true,false]⟩)
#eval display (reply ⟨[],[],[true,false,true]⟩)
LEAN
```

Compilation and replay passed. A first interactive probe used the ambiguous
short name `hidden`. Renaming the request to `privateProbe` resolved that
probe. The named declarations above use at most `propext`. This focused
check covers the reference only. Full audit, author comparisons, exact
selection, installation freshness and acceptance belong to the coordinator.
No shared construction or repository file changed.
