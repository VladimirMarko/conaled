# Keeping local names in a proof of admission

Use `shared` when several guards refer to a binding, or when inspecting
an inlined inequality has become difficult. Keep [`emit`](uniform.md)
for seeing small inequalities directly in terms of the inputs. Both
prove the same statement. The execution command is unchanged.

## Replay

Run from the root in the project shell with Bash.

```bash
lake build Examples.SharedChoiceReplay
choices() { lake env lean --run scripts/ChoiceObligations.lean "$@"; }
head_args=(family n given v below succ:n)
chain=()
for i in {1..6}; do chain+=(let v mux:v:v:v); done
src=("${head_args[@]}" "${chain[@]}" return succ:n v)
out=$(mktemp -d)
choices emit "${src[@]}" > "$out/Inline.lean"
choices shared "${src[@]}" > "$out/Shared.lean"
wc -c "$out/"*.lean
cat "$out/Shared.lean"
lake env lean -EhasSorry "$out/Shared.lean"
bad=("${head_args[@]}" take a succ:n v let v succ:a return v v)
choices refute-shared 3 1 "${bad[@]}" > "$out/Failure.lean"
lake env lean -EhasSorry "$out/Failure.lean"
python3 scripts/test-choice-obligations.py
```

Each `let` or `take` introduces a numbered local in binding order.
The right side uses earlier locals. A take adds a guard before continuing.
In the negative example, the input 1 is legal, the take accepts 1 in
Fin 4, then token 16 tries to return 2 in Fin 2. Changing the reported
position fails replay.

For a hand proof, try `choices shared "${head_args[@]}" let saved v let v
succ:v return v saved`. The last three lines of the goal read

```lean
    ∀ u0 : Nat, u0 = v →
    ∀ u1 : Nat, u1 = (v + 1) →
    u0 < u1
```

Replace `grind` with `rintro n v _ _ _ rfl _ rfl` followed by
`exact Nat.lt_succ_self _`. Swapping the two lets saves the new value.
[Checked examples](../../../Examples/SharedChoiceReplay.lean) prove the
first order works for all inputs and refute the second at (3,1).

## Contract

[The command](../../../scripts/ChoiceObligations.lean) prints the input
tokens in the theorem. Compare these with the intended input. The
printer and shell are outside Lean. Replay parses those tokens and
checks the arithmetic by conversion. Renaming a binder consistently
or replacing a tactic with another valid proof is fine. A changed
scope or obligation that breaks conversion is rejected.

[The construction](../../../Examples/SharedChoices.lean) uses the
typed program itself as the shared syntax. An equation constrains a
universally quantified local to its computed value. This introduces
no extra input restriction or free choice. `Program.shared_iff` relates
these premises to the old substituted plan in every initial environment,
even after a typed substitution. `shared_iff` transfers the result to
compiled totality over the original domain and supplied finite input.

`Program.trace_eq` gives equality of the entire trace. This preserves
successful choices and the accepted prefix, name, position, bound and
value at first failure. `Family.answer_iff` connects each particular
successful answer to the original judgment on legal inputs. Negative
replay uses `failure_iff` before the original rejection rule. The
generated proof must still pass Lean. A timeout says nothing about
whether a legal input fails.

## Size and checking

For the typed chain with k repetitions, `counts` proves that the
expanded value has 3^k marked references and the shared values together
have 3k + 1. Substitution triples the previous count. Each shared
binding uses the previous slot three times and the return reads one
slot. This counts variable occurrences in value expressions, excluding
bounds, binder declarations and the theorem header. `selected` proves
that every legal input is returned unchanged. The parser link for six
repetitions is checked separately.

The header repeats the tokens once. Charge each printed source name and
literal by its byte length including quoting. The grammar accepts ASCII
identifiers and decimal numerals. Binary construction of a literal with
d decimal digits prints O(1 + d) arithmetic syntax, since each bit uses
one doubling and at most one successor. Each body token contains at most
one operation with at most three arguments. Each generated reference
costs O(log(k + 2)) bytes for k bindings. For source byte count S and
this fixed grammar the whole shared output thus costs
O(S + (k + 1) log(k + 2)) bytes, assuming linear token-list formatting.
The repeated inlined output already needs at least 3^k bytes for the
references alone.

One local run of Lean 4.35.0 used the two commands above at 0, 2, 4 and
6 repetitions. For the last two rows use these bodies after the header.

```text
let w mux:v:n:v return succ:n w
let w mux:v:n:v take a succ:n w take b succ:w a take c succ:a w return succ:w c
```

For each file use `lake env lean -EhasSorry -j1 -Dprofiler=true
-Dprofiler.threshold=0 FILE`. Each timing pair gives the profiler's
tactic execution and type checking categories in milliseconds. They
are separate observations, with no claim about total elapsed time.

| Body | Inline bytes | Shared bytes | Inline ms | Shared ms | Explicit split goals, inline / shared |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 | 325 | 283 | 89 / 15 | 87 / 16 | 1 / 1 |
| 2 | 468 | 442 | 218 / 32 | 157 / 31 | 2 / 4 |
| 4 | 1346 | 602 | 1400 / 35 | 187 / 36 | 2 / 16 |
| 6 | 8848 | 762 | conversion timeout | 217 / 41 | unavailable / 64 |
| branch | 373 | 361 | 175 / 31 | 161 / 30 | 2 / 2 |
| three takes | 644 | 590 | 335 / 54 | 272 / 52 | 2 / 8 |

The inline proof uses `split_ifs` and `omega`. Replacing everything
from `intros` on with `grind`, as in the shared output, gave 1350 / 35 ms
at four repetitions. Both inline variants at six hit the default
heartbeat limit at [conversion](../dependent-elaboration-cases.md#expanding-bindings-before-checking-a-guard-925)
before either tactic could help.

For a separate case count, insert `all_goals trace "leaf"` before
`all_goals omega` in the inline output. In the shared output replace
`grind` with the following diagnostic sequence and count the same trace.

```lean
  repeat' first | apply And.intro | intro
  all_goals try split_ifs at *
  all_goals trace "leaf"
  all_goals omega
```

This counts arithmetic goals after the indicated tactics. The shared
probe separates the guards and return before splitting. For three takes
this gives four obligations with two branches each. The inline probe
keeps a conjunction under the same split. Distinct local variables also
allow independent splits even when equality forces them to coincide.
These counts do not measure internal decisions of `grind`. Neither the
size argument nor these samples establish a search bound, execution
savings, or a transformation for effectful terms.
