# A 30-byte proof in restricted second-order arithmetic

The [example](../../../experiments/monitor-rca/ProofExamples.lean) proves
a conjunction. Its left side is induction for **i ∈ Y or i < k**,
universally closed over the set Y and the number k. Its right side
says that for any two numbers there is a set containing both.
The two numbers may coincide.

[Checking](../../../experiments/monitor-rca/ProofCheck.lean) a file
against a goal returns either a diagnostic or an inhabitant of the
pinned calculus's proof type at that very sentence. The proof includes
the chosen axiom multiset, evidence that each belongs to RCA₀, and a
derivation satisfying the comprehension restriction. No appeal to
completeness or to the classical enumeration of formulas is needed.

## Replay

Follow the [pinned setup](subsystem.md#replay). The ordinary replay writes
and checks a temporary binary file, compares every byte with a literal
fixture and tests rejection after a change that captures a name. To
keep the file and verify it in a separate invocation use a fresh path.

```sh
file="$work/example.rca"
bash experiments/monitor-rca/replay.sh "$work/revmat" export "$file"
od -An -tu1 "$file"
bash experiments/monitor-rca/replay.sh "$work/revmat" check "$file"
```

Each invocation rebuilds the isolated experiment and audits it.
Export refuses to overwrite an existing path. The [CLI](../../../experiments/monitor-rca/ProofMain.lean)
expects the specific conjunction above. A successful check exits zero.
Proof rejection exits one and reports the fault. File I/O can fail
separately. The Lean interface accepts any goal in the slice.

## Read the file by hand

All numbers below are individual unsigned bytes in decimal. Spaces
and newlines only separate fields in this explanation.

| Bytes | Action |
| --- | --- |
| 82 1 1 1 0 | Format 82, version 1. The shared induction axiom has one set and one number parameter. Matrix 0 selects disjunction. Matrix 1 would select conjunction. |
| 10 0 | Identity against that axiom. The shared context contains its negation. |
| 11 7 9 7 9 1 | Open a member branch with outer name 7 and inner name 9. Read 7 and 9 in that order. Choose bounded witness 1. |
| 21 22 21 22 | For each argument t derive t < t or its negation by identity and disjunction. Witness 0 instead uses truth twice, encoded as 20 20. |
| 23 24 25 9 25 7 26 0 | Conjoin the two instances, introduce the set, close number 9 then number 7, and weaken the empty context by the negated scheme 0. |
| 12 13 | Conjoin the two completed branches in their common context and finish with a singleton stack. |
| 33 30 32 | Independent prefix target. Conjunction of induction 0 and the member sentence. Induction 1 uses 31. |

The [wire grammar](../../../experiments/monitor-rca/ProofStream.lean)
uses these two leaf shapes and arbitrary binary conjunction trees.
All branches share one selected axiom. The two live names must differ.
The [actual rule applications](../../../experiments/monitor-rca/ProofLeaves.lean)
use the calculus's shifts, so the two references must resolve to slots
1 and 0. Names disappear after that check. The witness is substituted
at the terms of the two atoms. The [tree builder](../../../experiments/monitor-rca/ProofTree.lean)
combines equal contexts. This compression fixes the local contexts
and instance shapes by the grammar. It cannot represent arbitrary
sequent permutations, matrices, witnesses, cuts or proof objects.

## What the checks establish

* [`scan_emit`](../../../experiments/monitor-rca/ProofDecode.lean)
  reconstructs a subtree on any stack and remaining input with enough
  fuel. The byte length supplies the fuel. The [packet proof](../../../experiments/monitor-rca/ProofPacket.lean)
  handles the header, stack boundary and separate target. A target
  has an unambiguous end even with more bytes following it.
* `decode_iff` characterizes accepted bytes exactly as canonical exports.
  The decoder checks this by re-encoding. `check_wire` relates acceptance
  to the caller's serialized target. `sound` supplies derivability
  and truth in every small RCA₀ model. Round trip covers every plan in
  this grammar, including its names. It makes no claim of recovering
  the bytes of an arbitrary external derivation.
* [Examples](../../../experiments/monitor-rca/ProofExamples.lean)
  accept a consistent renaming and a different three-leaf proof.
  Capture, missing scope, swapped references, a mismatched axiom or
  premise, a broken rule, truncation and changed targets fail. Witness
  2 denotes a universal set quantifier over truth. `forbidden_invalid`
  excludes it from bounded comprehension. Opcode 27 is reserved for
  unsupported cut. All these mutations can leave the requested
  conclusion provable. Compare the independent [nonderivability
  proof](rich-proofs.md) for unrestricted monitor compactness.

## Which machinery transfers?

The pin supplies [deep axioms](https://github.com/flgrubm/revmat/blob/5e25cc92773cd1e54ceca1b32a0372769a763bfa/ReverseMath/Deduction/Axioms.lean),
closure and substitution. Foundation supplies
[restricted LK](https://github.com/FormalizedFormalLogic/Foundation/blob/175a8c13eef6b4f768821cda0b9c1d6c344ae8ff/Foundation/SecondOrder/LK/RestrictedComprehension.lean)
and dependent rule constructors. The file selects explicit instances
and their boundedness proofs. No decision procedure for membership
in the whole theory is assumed.

Foundation also has [first-order proof coding](https://github.com/FormalizedFormalLogic/Foundation/blob/175a8c13eef6b4f768821cda0b9c1d6c344ae8ff/Foundation/FirstOrder/Arithmetic/Bootstrapping/Syntax/Proof/Coding.lean).
It offers a route to arithmetic representation for first-order
derivations. Our example needs a set parameter, a set existential and
a side condition on a formula used to instantiate it. A first-order
encoding would also need a checked interpretation of those judgments.
The present file stays with the actual second-order rules. It selects
no theory for the [incompleteness programme](https://github.com/VladimirMarko/conaled/issues/761).

The encoder passes a tail down the tree. The decoder consumes at least
one byte per step, then compares the target and canonical bytes.
Input, stack, tree, regenerated bytes and proof objects can all occupy
memory. Totality in Lean gives no machine stack guarantee for deep trees.
The mathematical result concerns lists of bytes. Reading a disk file and
executing the compiled checker additionally rely on the runtime, I/O
and compiler. The kernel checks the general proofs at the pin.

Internal verification would require arithmetic codes and provably
adequate operations for byte lists, stack runs, projections, target
comparison, substitution, fresh names, axiom recognition and the
bounded-witness test. One must relate those operations to the external
checker and account for their totality in the chosen theory. The
restricted grammar is insufficient for coding proofs of the entire
theory or exporting the classical monitor derivations.
