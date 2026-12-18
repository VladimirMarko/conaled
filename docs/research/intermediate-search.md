# Discovering a packet program from two ends

For [#1337](https://github.com/VladimirMarko/conaled/issues/1337) an author
wants to recover three fields from a word and predict its size before
assembly. The payload x is arbitrary. The tags y and z each occupy one
bit. The output relation requires the reader to recover z, x, y at their
offsets and the prediction to equal the actual length. The edited reader
exchanges tag roles. There is no promise about size on untagged inputs.

A payload length n suffices for the prediction n+2. Could the compiler
reuse that representation for everything? `collapsed_input` proves that
**no function from n alone** can recover the packet. Keep both tags fixed
and change the single payload bit. Even uncomputable decoders would have
to give two different answers on 1. The compiler can still emit ordinary
code when given the fields.

## The checked calculation

1. [PacketRoute](../../experiments/expressions/realize/PacketRoute.lean)
   uses a one-entry goal index in [discover.py](../../experiments/expressions/realize/discover.py).
   The key `fields` retrieves the operand lists for the two modes of the
   [reader characterization](../../experiments/expressions/adequacy/Orders.lean).
   The list is a hint. Lean proves that reading the fields is equivalent
   to equality with the direct Lean expression. This specific theorem
   supplies the reverse implication.
2. Work backwards from that list. For a concatenating gate, ask the
   children for the corresponding prefix and suffix. For a gate that
   appends its first argument after its second, exchange them. Repeating
   this exchange at every node reverses the leaf order. The proposer
   uses string reversal. The checker decodes each node using the actual
   provider law. `physical` relates the raw gates to decoded summaries.
   `expand` interprets the leaf list by substituting the input words.
   Equality of decoded keys is sufficient for every packet. No
   injectivity of a particular factor window is assumed.
3. [SizeRoute](../../experiments/expressions/realize/SizeRoute.lean)
   keeps the [three compatible pairs](joint-choices.md) of producer and
   size reader. The target constrains tokens, external calls and optionally
   the reader. The checkpoint must contain the encoded pair (n+2,n+1)
   before projection. For the same code, `budget_iff` identifies the
   numeric call test with existence of an execution plan with a defined
   result and a universal condition on its completed logs.
   [Delivery](execution-choices.md) gives the forward image bound.
   [Relation transport](../../SquareKit/RelationTransport.lean) moves
   this bound back to the plan. This is a sufficient input condition,
   without inverting the relation or computing a plan from that condition.
   The plan comes from a supplied implementation. `no_delivery` shows
   why the domain check matters. When a demanded query is unavailable
   even the empty postcondition passes on all completed runs.
4. [Meeting](../../experiments/expressions/realize/Meeting.lean) retains
   one wiring and one joined count witness. `meets` proves the field,
   intermediate value, size, delivery and budget facts together.
   `ordinary` runs the existing Cartesian stack compiler with arbitrary
   saved tails and window. Its output is the projection of the direct
   result. `backward_law` gives the same projection from raw gates.
   The stack acts on summaries. The executable full word uses the decoded
   expression. [Probes](../../experiments/expressions/realize/Probes.lean)
   also supplies a small executable count interpreter. `matches_code`
   checks it at the boundary and exit for the supplied plus-two query.
   The call bill belongs to the relative code semantics. There is no
   claim about the host interpreter's instructions or a general compiler
   for partial functions.

## Search, substitution and repair

[SelectSize](../../experiments/expressions/realize/SelectSize.lean)
filters six pairs to three, then ranks feasible rows by token count plus
calls. Full exclusion is equivalent to absence of a row passing these
tests, using the enumeration theorem. For the checkpoint and a zero-call
limit the fragment is exhausted. Other algorithms might still work.
At fuel two the checkpoint row has yet to be seen. Zero fuel gives
unknown even for raw output.

For the word, a binary tree uses letters a, b, c for x, y, z. Prefix
`+` applies the target's binary gate. The three typed variables of the
hole are instantiated simultaneously in the outer context by `plug`.
The CLI restricts this environment to permutations. Variable b outside
a hole for example stays b. `splice` proves the substitution law even
for general expression arguments. The replay certificate checks the
actual substituted tree. There is no binder traversal in this fragment.

The untrusted generator tries an extra a followed by trees in increasing
leaf count. Each finite attempt compares leaf strings. Repeated a
counts twice. An alternative iterator that proposes a forever is cut
off after twelve tries with one distinct term. Fuel bounds proposals
separately for each search. It does not bound recursion depth, term size,
kernel work, host failures or time. A failed screen has no authority
to rule out other solutions. A hand proposal bypasses that screen.

The [original request](../../experiments/expressions/realize/request.json)
asks for `cab`. The raw reader accepts both the remote and local count.
The manual Lean program uses left association and local addition.
The generated program uses right association and a query. Both recover
0011 and size four on x=01, y=1, z=0. The stack listing uses two carry
gates. The [transfer](../../experiments/expressions/realize/transfer.json)
was set by another agent after freezing the solver. I fixed the reversed
provider, exchanged tag convention and checkpoint requirement in the
brief. The setter chose the context, pattern and limits and predicted
the filling and answer independently. Only additional checked clients
and the replay harness followed the trial.

The logical demand changes to `bac` while the physical demand remains
`cab`. With environment `bca`, filling the hole in `+c?` with `+ca`
supplies a then b. The sample gives 1010 and four using two roll gates.
Retaining `+ab` fails the key check. Retaining the remote producer alone
fails the checkpoint test. Projecting its raw number as if it were a
pair already fails at zero. Each repaired path must meet the other
using the same assumptions.

| Proposal | Prior failed word attempts | Count rows inspected by selector | Lean source bytes |
|---|---:|---:|---:|
| Original automatic | 5 | 3 | 264 |
| Explicit +ab and direct | 0 | 0 | 264 |
| Edited automatic | 10 | 3 | 267 |
| Edited without the outer pattern | 28 | 3 | 267 |

Each automatic row also builds the six-pair inventory and consults the
one-entry reader index. The explicit route still looks up the reader.
The two independent target selections used for joining pay for their
own scans. The saved requests cost 128 and 132 bytes, and the two row
names cost seven and six bytes including newline. Counts omit library
loading, string lengths traversed, and proof elaboration. Replay rebuilds
four support modules once, checks six positive files including two
duplicate comparisons, and rejects two. A second audit covers the four
support modules and all six accepted clients in distinct namespaces. Each positive term supplies a
physical expression and count plus two decidable obligations. The direct
Lean word needs only two appends and no proposals. Searching earns its
keep here only if removing caller decisions is worth the extra work.
This small experiment measures neither general lookup quality nor
speed. In particular a proof of existential availability in another
setting would still require an effective witness.

## Replay

Run `bash experiments/expressions/realize/replay.sh` in the development
shell. The first line names the evidence directory. In that directory
inspect `base.json`, `edit.json`, `raw.row`, `checkpoint.row`,
`Auto.lean`, `Edited.lean` and `checked/*.rejected`. The harness
demonstrates three entries.

* Start at the reader by saving the normalized request. It records the
  hole, variable bindings, provider and limits. The printed residuals
  are recomputed on reopening. Supply a term with `--term` or let it
  search. Use `?` as the entire pattern to leave the structure open.
* Start at the target using `lean --run SelectSize.lean 5 1 project 3`
  in the prepared module environment. Supply its result with `--row`.
* Reopen both files in a new process. Replay in a separate directory
  without either proposal implementation. Lean checks the solution
  against independently pinned reader mode, provider and limits.
  The pattern guides construction. Only the semantic contract and hard
  limits are pinned. The generator is local experiment code. Treat
  arbitrary submitted Lean source as code, never as passive data.

The saved term references the library. Its bytes exclude the checker,
the raw inputs, transitive proofs and the independent pin. A proposal
is unverified until replay. The index, finite fragment and bounded
iterator leave general discovery and proof search open.
