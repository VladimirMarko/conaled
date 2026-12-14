# Can the author choose when two edits are the same?

**Keep the proposed small language as a trial. Compare it with a library
of document transformations in direct Lean.** Let an author define an
edit by what survives it. For the document below a pair of small records
is enough to decide agreement on unbounded inputs and generate stack
code. No generic model interface, program grammar or quantification over
interpreters is needed on this route. The price is a commitment to a
particular observation before the next interpreter arrives.

## A document with a temporary heading

This is a paper design. A document has a heading H and body B, each any
finite list of bits, including empty. Observe both final words exactly.
Ignore the intermediate writes, their number and their grouping. Allow
appending a bit to either field, copying either field onto the other,
identity, sequencing and `localHeading p`. Run p on the incoming document,
then restore the original heading while retaining the body's new value.
All operations are pure and total. This scope saves state. It introduces
no source variable. A body permitted to name several shadowed saved
headings would require a different account of scope.

Consider this edit, with sequencing from left to right.

```text
localHeading (append H 1 then copy H to B) then append B 0
```

On words (h,b) it returns (h,h ++ [1,0]). On ([0],[1]) it returns
([0],[0,1,0]). Restoring the heading before copying loses the 1.
Copying B to itself in place of copying H passes the sample ([],[1])
and fails on ([],[]). Another tempting mistake is to forget all
temporary writes immediately. Identity and appending 1 to H agree
under localHeading alone, yet adding a copy to B inside the scope
separates them. The body must still see the temporary heading.

## A different unit of author work

Use a direct function on documents as the first meaning. For the second,
each output field stores an input field and a constant suffix. Allow
authors to give both rows simultaneously. Decode row (i,u) at d as
`d[i] ++ u`. Identity has rows (H,[]) and (B,[]). For append, change
the corresponding identity suffix to the singleton. Copy replaces the
destination row with the source row. For p followed by q, replace
each q row (j,v) by (i,u ++ v) where p's row j is (i,u).
For localHeading replace just the final heading row with (H,[]).
The example compiles to (H,[]) and (H,[1,0]).

The comparison maps rows to functions by decoding. For every pair of
tables and every input, sequence decodes to function composition by
associativity of append. Restoration commutes with decoding by projection.
These facts and the primitive cases let the author build a direct update
and its table together, keeping the proof of pointwise agreement through
every composition. Alternatively instantiate a generated-program
induction with this relation if the source is supplied separately.
No law about arbitrary polymorphic functions is needed. Idempotence of
localHeading follows by replacing the same row twice. The edit
`localHeading (append H 1)` and identity have identical tables.

There is a cheap independent check. **One document ([0],[1]) determines
the whole table.** Each output starts with its input field's identifying
bit, followed by exactly the suffix. Thus for two tables agreement here,
equality of tables and pointwise agreement are equivalent. This proves
uniqueness of the table representing a function when one exists. It
gives no reconstruction of the written edit. Even the example's full
answer at this test can be forged by an implementation that always
writes [0,1,0] to B. It fails on an empty heading. Require a table or
a proof that the submitted function decodes from one. Never infer that
premise from a passing test.

This changes what an author can invent cheaply. A simultaneous exchange
of heading and body needs two rows, a direct function and a projection
proof. It fits the existing comparison and compiler even with no source
constructor for exchange. A grammar with just the primitives above
cannot express it. Before the first copy both origins are unchanged.
A copy collapses them to one, and restoring a saved heading can only
restore its earlier origin. More precisely, induct on edits to exclude
the swapped pair of origins. The other three pairs are identity and two
constant maps, closed under composition, and restoring H always fixes
the first origin. A new primitive or a richer binding discipline would
work. An open algebra can add an operation too, with an interpretation
and compatibility evidence wherever it is used. If source legality
matters, admitting arbitrary rows silently enlarges the language.

Conversely an author with a tree or a program still abstract over edit
operations can count attempted writes, including those later restored.
No function of these rows recovers that count, by the identity example.
A counter can interpret the operations before quotienting if it need
not validate the erased-write equation as an equality of counts. For a
different obstruction, an edit appending the entire current heading to
the body has no row. At empty inputs its constant suffix must be empty,
then two nonempty singleton inputs require an output of length two.
These limits concern the chosen representation. Both rival presentations
can be libraries in the proposed language.

## Execution and evidence to request

* Take words as the ground type and documents as products. Use
  [Certified.fst, snd, comp, primitive and pair](../../../../Applications/Stack/Machine.lean)
  to select the input for each row, append each literal bit in order
  and pair the results. The only domain instructions needed append
  zero or one to a word. Prove by suffix induction that the arrow's
  specification is decoding. Then `Certified.correct` preserves every
  typed stack tail. Pair's right-to-left order is harmless here. Run
  the actual generated sequence with the example and empty tail, and
  retain a nonempty-tail test. List operations remain in the host.
* Supply the exact authored declarations, selected operations, direct
  formula, table, compiler invocation and executable inputs together.
  Have a reviewer replay the equation to the independent formula and
  the link to the code actually run. Recheck the wrong copy and the
  forged constant separately. If source text is parsed, compare the
  resolved edit against an independent expected edit. Equal rows cannot
  detect a dropped temporary write. Any optional optimization can be
  omitted, with the same observation and proof required on either path.
* [The prior comparison](../next.md) asks for coverage of related
  arguments. Here every document is legal. [StackMachine.across_iff](../../../../Applications/Stack/Comparison.lean)
  compares two interpretations of a common first-order term. A table
  and an independently supplied function do not by themselves provide
  those inputs. [The branching proof](../../../../experiments/expressions/histories/alternatives/Branches.lean)
  shows how hiding distributes across sequencing and how premature
  pruning fails. Our corresponding obligation is the row substitution
  equation, with restoration delayed until scope exit.
* [The five-point comparison](../../../../experiments/expressions/assignment/Contrast.lean)
  checks the assignment and translated term separately. Reuse that
  discipline. Its [finite assignment library](../../../../Examples/AssignmentLibrary.lean)
  tabulates operations on finite points. Two field names do not make
  the words finite. The [selector criterion](../../../../experiments/expressions/binding/many/Sharp.lean)
  concerns bounded projections and parity. Its [changed dependency](../../../../experiments/expressions/binding/many/Changed.lean)
  motivates the forged constant control. Our single test needs its own
  proof and says nothing about binder resolution.

## Decision test

The strongest reason to keep the proposal is that the
[history author](../../../../experiments/expressions/histories/extension.forms)
already defines a generated class and proves a simulation with ordinary
functions and predicates. The absence of a general inductive declaration
in the reader need not block this particular table experiment. Try two
projections and pairs before adding syntax. Charge any host-supplied
lists, induction, compiler adapters and proof machinery explicitly.
Supplying the entire row algebra as a host export would bypass the test.

Freeze the example, baseline library, assistance and replay obligations
before the independent extension. Compare a direct library, the same
construction through author expressions and a retained source with a
late interpreter. Record setup separately from changed definitions,
repeated laws, failures and reviewer work. The exchange and write count
are exposed controls, unsuitable as withheld tasks. Prefer retaining
source if an important new observation forces authors to reconstruct
discarded work. Prefer the simpler library for final-word clients if it
still admits the new edit and avoids repeated interpretation proofs.
A new language earns a place if authors can change the representation
and comparison themselves and reviewers can trace the change to execution
with less repeated host work. No such advantage has been measured.

I inspected the linked code and programme records at
`c386cec0a66f43fcaa95d823e5df9b8d76c5b772`. I received the shared
brief and inherited coordination messages, including earlier review
requests. I saw no other current assessments or withheld extension.
No builds or trials were run. The document proof, separation results,
author encodings, code generation and independent replay remain to check.
