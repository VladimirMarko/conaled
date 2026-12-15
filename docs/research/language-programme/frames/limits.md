# Limits of complete frames on two word inputs

Keep the complete-frame approach for clients that concatenate independently produced results. Both arguments can stay binary words on the ordinary word stack. **A shared adapter fails even if only complete results from the same input pair have to compose.** It can work for a single final observation. Keep those contracts separate.

I inspected conaled at `2d963012b771dd40358b104ebe652c2f21a06165`. Short filenames below refer to `experiments/expressions/capability/`. The new arguments are on paper.

## What the target observes

Fix independent adapters `L(x)`, `R(y)` on arbitrary finite bit words and one decoder `D : Word → Option Word` on the result alone. For every source term choose one `BinaryCode` independent of the inputs. Execute using ordinary append. Require `some (user_direct t x y)` and the exact original typed tail. A complete result for `a` followed by one for `b` must be complete for `ab`. Juxtaposition denotes append and ε denotes empty. For the obstruction even repeating each complete result independently suffices. Rejection of malformed inputs, streaming, code identity and costs are separate observations.

The probes are real source terms. The references return `x,y` and `need` returns ε by exposing the freshly bound value (`author.forms` lines 60–65, 85–131 and `Context.lean` lines 28–32). The source can concatenate any positive number of copies. `Frames.lean` lines 15–54 already use this closure for nesting and binders. Its stream alphabet contains entire words. The stack guarantee in lines 56–62 is for streams.

## A collision no partial decoder can repair

Every binary result is a **nonempty sequence of occurrences** of the two input words. This includes terms with lets, pairs and projections. Evaluate the code on singleton position markers with list append. Use `Point.lean` lines 10–24 (`binary_rel`) to relate this trace to expansion by the actual inputs. Nonemptiness follows by the same lemma since both initial traces are nonempty and append preserves this. `Examples/ScopeLibrary.lean` lines 22–33 give the corresponding run for every tail.

Take `x = y = w ≠ ε` and a common encoding `u`. Whatever the compiler chooses, the reference produces `u^m` and the reset probe `u^n` with `m,n > 0`. Repeat the first result `n` times and the second `m` times. The same bits must decode to both `some (w^n)` and `some ε`. This works even for `u = ε`. It uses neither global preservation of append nor any decoding of fragments. For the specific `XX, YY, XY` recipes of `Frames.framed` the collision is immediate at `XX = XY`.

Two stronger necessary tests apply under the same contract.

* Each adapter is injective by varying just its reference input. Neither can ever emit zero bits. Suppose `L(x₀) = ε`. The second reference must use the right argument since its answer varies with `y`. If the first reference also uses it, both outputs are positive powers of `R(y)`. Choose `y` with exactly one of `x₀,y` empty and repeat as above. Thus the first reference uses only the left argument. The reset probe also uses only the left argument by comparison with the second reference at nonempty `y`. Now vary `x` to a nonempty word. The first reference and reset are positive powers of `L(x)`, again impossible. Exchange sides for the other adapter.
* Unless both payloads are empty, the two encodings cannot even commute. Otherwise all expanded traces commute. The reset result `p` and a nonempty answer's result `q` have positive bit lengths by the preceding test. Then `p^|q| = q^|p|`, since these equal-length words commute and hence both start their common product. Repetition gives the same contradiction.

These local tests alone cannot certify a decoder for fixed recipes. Try `L(x) = 0x`, `R(y) = 1y`. The images are injective, nonempty and always start differently. But `YY YY` at `y = ε` coincides with `YY` at `y = 1`. A single decoder would owe ε and 1 on `1111`. Test collisions across assignments too.

## Sufficient conditions and a binary instance

For fixed reference and reset recipes, consider all nonempty sequences of those outputs paired with the corresponding concatenated answers. Generate sequences for each assignment separately, then take their union. A deterministic partial decoding on these results exists mathematically exactly when equal bits always carry equal answers. Necessity follows from determinism. For sufficiency return that unique answer on the domain. This gives no parsing algorithm. If clients mix results from different assignments, allow that mixing **before** testing uniqueness.

A convenient constructive test uses `D(ε) = some ε` and the following law for each of the three recipes `c` with answer `a`, for every bit suffix `s`.

```
D(c s) = Option.map (fun b => a ++ b) (D s)
```

Composition follows by two applications and associativity. The empty case prevents vacuity from an everywhere-failing decoder. This test requires malformed suffixes to remain rejected. Closure on complete results alone leaves such suffixes unspecified.

Use token `0` for either empty payload. For nonempty payloads use `1`, a role bit, each payload bit `b` as `1b`, then `0`. Consume two tokens at a time. Emit the first payload for matching roles, otherwise ε. Treat the shared empty token as a third role. Reject truncated tokens, noncanonical long encodings of empty and unmatched final tokens. Each complete token has a unique end, so `XX, YY, XY` satisfy the suffix law even for identical inputs. Role separation at the empty pair is unnecessary. A nonempty payload of length `k` costs `2k+3` bits per occurrence, an empty one costs one. Every frame copies two tokens into the logical stream. Actual append work also depends on tree shape.

Reuse `Frames.simulation` with this law, then specialize `SquareKit.Author.executes` to words. Check all scoped terms, all suffixes and all saved tails independently. A suffix is input to the decoder. A saved stack remains untouched. The generic transfer handles arbitrary related fresh assignments. No source term reaches the parser.

## Why the composition premise matters

For a final answer only, use the same self-delimiting payload code `(1b)*0` at both positions. During lowering collect the sequence of free input occurrences, interpreting concatenation as sequence append and reset as running the body with the empty sequence in its new slot. This works under nested binders by the same fold. Emit one leading copy of the first argument followed by the collected occurrences. The fixed decoder skips one token and concatenates the remaining payloads. Even the empty sequence has a binary program. But concatenating two compiled first references at `x = 1` yields three decoded ones. This loses independent composition of completed outputs.

For literal results retain `Point.criterion` and `Context.no_uniform`. `Context.encoding` additionally assumes global preservation and two nonempty decoded inputs. The extra fixed slot in `Context.supplied` widens the context and the target operation in `Client.cleared` widens the signature. Both preserve literal answers and avoid framing costs. Prefer them when those changes are allowed.

## Evidence limits

I had the shared brief, issue and inherited coordination history, with no prior role in this assessment or access to peer findings. I inspected the pinned definitions and capability report. The local index quick check passed. A private Python model checked all 49 ordered input pairs of length at most two, all 39 recipe sequences of lengths one through three and all 127 suffixes of length at most six, giving 242,697 suffix comparisons. It also checked the final-only alternative on those pairs and sequences and its failed concatenation case. These tests cover the token rules. I did no Lean replay, proof audit, runtime measurement or author trial.
