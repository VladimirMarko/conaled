# One certificate for a family of choices

[Experiment #916](https://github.com/VladimirMarko/conaled/issues/916)
asks whether a [named program](named-choices.md) works for every legal
argument. Keep the obligation generator as an optional tool for small
programs. The author can see the arithmetic, change the proof and replay it
against the same tokens. For an exact symbolic description of the answer,
the existing judgment is already a good direct interface.

## Run, inspect and replay

From the development shell at the root, use Bash to run

```bash
lake build Examples.ChoiceCertificates Examples.SharedChoices
choices() { lake env lean --run scripts/ChoiceObligations.lean "$@"; }
src=(family n given v below succ:n take a succ:n v take b succ:n n
     let upper succ:b take c mux:a:1:upper a let k double:n return succ:k c)
choices at 3 1 "${src[@]}"
proof=$(mktemp)
choices emit "${src[@]}" > "$proof"
cat "$proof"
lake env lean -EhasSorry --stdin < "$proof"
python3 scripts/test-choice-obligations.py
```

The [command](../../../scripts/ChoiceObligations.lean) takes a header
`family NAME given ARG below SIZE` followed by the existing body grammar.
SIZE sees NAME alone. ARG can independently be any natural strictly below
that size. As before, each binder shadows earlier uses of the same name.
The program above accepts 1, 3 and 1 and selects 1 in Fin 7. At fixed
n = 3, changing v to 0 reduces the third bound from 4 to 1. Keeping v = 1
and changing n to 4 raises it to 5. Both earlier choices matter.

* `at N V` checks the input and executes compiled expressions. On failure
  it also computes the trace of accepted choices.
* `emit` proposes a universal proof. Success here means a source file was
  emitted. Check it in Lean. A failed tactic leaves the question open.
* `refute N V` requires a legal input and a failed run. Replay the
  resulting negative theorem in the same way.

For example, use

```bash
bad=(family n given v below succ:n take a succ:n v
     let d double:a let k succ:d return k succ:a)
choices at 3 1 "${bad[@]}"
choices refute 3 0 "${bad[@]}" > "$proof"
cat "$proof"
lake env lean -EhasSorry --stdin < "$proof"
```

Here 2 < 3 succeeds. For the other legal argument, a = 0 in Fin 4
succeeds but 1 < 1 fails at token 19, counting from the start of
`family` at 1. Swapping the operations to `let d succ:a let k double:d`
works universally. [Checked clients](../../../Examples/ChoiceCertificates.lean)
also characterize exactly the restrictions allowing `return n 0`, and
separate an impossible return into Fin 0 from vacuous success when no
input exists.

## What Lean checks

For the parsed [family](../../../Examples/UniformChoices.lean) p and an
explicit domain D, totality means that for each n satisfying D and each
v in Fin (p.size n), the machine returns some answer. The command uses D
constantly true. Only the header restricts v. Invalid syntax admits
neither a proof of success nor a counterexample via the trace interface.

[Requirements](../../../Examples/ChoiceObligations.lean) substitute a
binding into the remaining program. A take also records a strict
inequality before extending the substitution. Return records the last
inequality. Evaluation commutes with this substitution. Forgetting the
extra failure prefix gives exactly the original machine result, including
the chosen values, names and bounds on success. The prefix consists of
legal choices and the failing value is out of range. The equivalence
`uniform_iff` transfers a proof of all the inequalities to totality.
`Family.Total.selection` then recovers the derivation for the actual
machine answer.

The printer evaluates expressions with strings as its base carrier.
Lean re-parses the tokens recorded in the theorem and checks that the
printed goals agree by conversion. Editing a goal to an easier unrelated
inequality fails this check. Verify the token list against the intended
arguments. Shell tokenization and the printer are outside the proof.
Case splitting and omega are replaceable. The client `by_hand` uses
elementary inequalities instead. For a negative theorem Lean checks the
input, prefix, source location and failing values by computation.

## Cost and limits

For the 27-token example the generated proof uses six lines after the
statement, supplied by the command. The hand discharge takes eleven lines
including the same conversion. A direct proof applies `Family.checked`,
proves two inequalities and constructs the judgment in one nested term.
This also specifies the exact answer. Inferring only totality from that
stronger result takes three more lines. A concrete #913 replay substitutes
a numeral for v in the first take and replaces the header with
`input n 3`. It needs one command and one replay per input.

One local sample used `lake env lean -EhasSorry -j1 -Dprofiler=true
-Dprofiler.threshold=0` on separate files with the same imports and
`rich` for the three universal routes. Include `program` and `answer`
for the direct route. The last row uses three unmodified outputs of
[the concrete command](../../../scripts/NamedChoices.lean), summed for
v = 0, 1, 3 at n = 3. These are profiler categories in milliseconds,
not additive wall times or a stable ranking.

| Checked source | Tactic execution | Type checking |
|---|---:|---:|
| Generated universal | 437 | 83 |
| Hand discharge | 422 | 73 |
| Direct exact answer and totality | 610 | 198 |
| Three concrete certificates | 322 | 191 |

The main benefit is eliminating repeated author work over unbounded
inputs. There is a cost to substitution. Start with the same header,
repeat `let v mux:v:v:v` and finish with `return succ:n v`. With 0, 2,
4 and 6 repetitions the emitted files were 325, 468, 1346 and 8848 bytes.
Every step triples the references despite preserving the value. Keep
shared bindings before attempting larger clients. This sample measures
printed size only. It establishes no resource bound for arbitrary source
effects or for proof search.

The [shared replay experiment](sharing.md) now offers `shared` and
`refute-shared` on the same inputs. Try these when substitution duplicates
earlier expressions across branches or later guards.
