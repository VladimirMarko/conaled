# One proof in two dependent contexts

Keep proof reuse in the library. A Lean client can give one proof
in its original context, then use checked substitution at both
calls. The [named file](../../../experiments/expressions/graft/example.packet)
does this too, with a shorter file and more output. It still repeats
the same index in the telescope, the requested term and the solution.
Try inferring one of those copies before committing to the notation.

## Reading an open file

In the example, the index x lives in N. The payload p lives in B(x + 1).
We want the second projection of their packet, formed with first
component x + 1. Its type is B applied to the **first projection of
the packet**. Substituting double n for x therefore changes both the
projection and its dependent type. Red at n = 2 has index 5. Blue
has index 3. Either can carry the independently supplied value 1.

Remove the solve line and [the reader](../../../experiments/expressions/graft/packet.py)
still produces a Lean module. It gives each labelled call a typed
environment under the extra payload binder, plus a certificate
waiting for the proof. Restore the line to supply native at the
declaration index. The reader accepts just this proof constructor.
An incorrect index can make it through generation and fail in Lean.
A Lean author can instead supply any checked proof of the required
judgment through [share](../../../experiments/expressions/graft/Author.lean).

Each use names a substitution for the outer variable and maps the
payload to value. The ordered telescope is fixed. The reader reports
the starting line of each use and displays the expanded goals.
The Lean names m and .var m in these displays denote the sole index
variable in the relevant context, x before substitution and n after it.

Four questions have different answers.

* Which author use is reviewed? The plan holds the order and names. A separate pin checks the side and the plan, even for equal calls. A source digest checks the snapshot only. Two different edit histories leading to those bytes are invisible.
* Which free variable is changed? Site.select locates the payload in the projection syntax. Editing this selected leaf can change the expression, but entails no new typing judgment. The hidden variables of the family binder remain unavailable there.
* Which input can be substituted? A typed environment for the index, lifted through the payload declaration, replaces x by an expression on n and preserves the new value. The value lives in the fiber at the new index. Substitution composes on syntax. Different terms may have equal meaning at a particular input.
* Which proof is missing? A certificate declares a whole judgment with the term already specified. The unknown is its derivation. One closed proof in the original context fills both uses via separate checked substitutions. This operation does not invent the object term for an author’s question mark.

## What commutes

[Calls](../../../experiments/expressions/graft/Calls.lean) lifts the
typed index assignment with CertificateEnvironment.lift. The
declaration and the caller each have a payload slot. Lifting the
assignment through the declaration keeps the newest slot and
weakens the index expression. The theorem expanded identifies
both fields of the resulting term judgment. [Position](../../../experiments/expressions/graft/Position.lean)
proves identity and composition for these substitutions on arbitrary
expressions in this scope. It uses the existing arithmetic replacement
law. Its payload site follows all free uses of the lifted index. A
same-typed proof elsewhere in the file cannot identify this position.

[Translate](../../../experiments/expressions/graft/Translate.lean)
derives equality of administrative proof trees by transport_graft.
Translate after filling, or translate the open tree and fill its
mapped leaves with translated proofs. The leaf map preserves the
requirement index. Erasing instructions after source filling gives
exactly the original certificate graft. [Both laws](../../../experiments/expressions/graft/Commutation.lean)
apply at either use for every plan and supplied derivation. Equality
of ordinary trees obtained by interchanging erasure with translation
would require a further argument.

The ordinary route compiles each actual proof at its expanded
judgment. The [independent packet](../../../Examples/IndependentPacket.lean)
quotation law relates the translated source expression to the target
index code plus the separate payload load. Answer.runs uses the
existing stack machine theorem and substitution of meanings. For
any stack tail and inputs it preserves the tail and returns the index
computed in the substituted environment with the supplied payload.
Answer.recover_value requires membership in the fiber. Execution
depends on the common quoted expression. This argument covers
the specified projection fragment. It provides no interpreter for
arbitrary derivations.

## Author comparison

After freezing support, examples and instructions, another session
chose a change. Coordination messages exposed its answer to all
three authors. They also opened the driver together with the instructions.
Those runs are excluded. The setter placed the next [request](../../../experiments/expressions/graft/request)
and answer in separate private files and sent only hashes.
We requested GPT-6.3 Astra with high reasoning effort for three fresh
authors. Each received a starter, instructions and the request, with
a limit of three submissions and a stop at the first success. Lean
4.35.0 (commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc) checked
the entries. Actual model runtime configuration, token counts and
elapsed times are unavailable. All reported exposure to the earlier
worked case. None reported seeing the new answer in advance.
The new change was held out from support design. This is an informed
transfer trial with one observation per route.

| Route | Assigned bytes | Submitted bytes | Proofs | Manual expansions | Log bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Direct Lean](../../../experiments/expressions/graft/direct/Trial.lean) | 2329 | 661 | 2 | 2 | 0 |
| [Shared Lean](../../../experiments/expressions/graft/shared/Trial.lean) | 2239 | 493 | 1 | 0 | 0 |
| [Named](../../../experiments/expressions/graft/file/trial.packet) | 2174 | 324 | 1 | 0 | 1189 |

Assigned bytes include instructions, starter and request. Counts
exclude coordination, shell edits, reports, repository guidance and
the supplied driver. Proof counts are author expressions. Every
author changed one file and passed the first submission without
a repair. Each submission ran Lean twice, on the answer and
[the independent check](../../../experiments/expressions/graft/Intent.lean).
Named also generated 491 bytes of Lean. The trial driver signalled
success by exit code alone. The replay prints a final verdict.
All arms shared the prepared library, including the existing native
proof constructor. The direct task explicitly required reconstruction.
These are obligations under the assigned interfaces. They give no
speed comparison or reason to limit ordinary Lean abstraction.
The 95-line Python reader and the typed library are additional setup.
After the trial we removed unused support declarations and added
the explicit commutation clients. The original answers replay unchanged.

The checker pins the plan, review side and both instantiated expressions.
At n = 2 it also checks 44 and 100. [Controls](../../../experiments/expressions/graft/checks.py)
exercise stale bytes, a dependency reversal, a captured index,
duplicate and missing labels and an ill-typed solution. The equal-call
case deliberately fails the selection pin after producing identical
packets. The reader and this file association are trusted. Python uses
the ordinary Forms tokenizer. The packet grammar is separate, with
no claim of a verified translation from general Forms.

## Replay

Run `bash experiments/expressions/graft/replay.sh` at the repository
root. Expect rejected modules BadGoal and SwappedCheck, followed by
three passed trials. In the printed directory, run
`python3 -B packet.py example.packet New.lean` with a fresh output
name. Exit 2 emits an open plan, 0 a proposed solution and 1 signals
a reader error on a well-formed command line. Use `--revision` with
the digest of the source bytes under fixed support. Check New.lean
in the project shell with the printed directory added to LEAN_PATH.
A successful check alone does not enforce a separate review pin.
