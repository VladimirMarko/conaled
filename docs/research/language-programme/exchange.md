# Which packet did the substitution produce?

For [#918](https://github.com/VladimirMarko/conaled/issues/918), keep contextual
LF as an independent check on binding. The [previous experiment](interaction.md)
placed a Lean program and an LF example side by side. Now the Lean program
supplies both a substitution problem and a proposed solution to Beluga.
They can disagree even when the compiled answers coincide.

## Common language

In a context of `n` ground variables, an index is a variable, successor or
doubling. A packet selects the standard or last element at an index, or binds
an index and continues in a context of size `n + 1`. The right side of the
binding sees the old context. The continuation sees the new variable at
slot zero. The [LF signature](../../../experiments/contextual-packets/Packets.bel)
uses a function for that continuation. It also admits `standard zero` in
the empty context. The compiler cannot even supply a closed ground term
with the frozen primitives. Interpret the ground type by the empty type
and both unary operations by identity to obtain `no_zero`, including for
terms using products and lets. Conversely the common index grammar omits
the compiler's product projections and let expressions.

The [Lean representation](../../../Examples/ContextualPacket.lean) makes
a simultaneous substitution from `n` to `m` a vector of `n` indices over
`m` variables. Lifting adds the newest variable and weakens the older
images. `Sub.lower_lift` and `Sub.lower_comp` say this agrees with the
compiler's typed substitution. `Body.lower_subst` carries the result through
both selections and binding. This lets us reuse the earlier tree composition
law and the [quotation injectivity proof](../../../Examples/FinalPacketComparison.lean).

For **any** common body, substitution and proposed common result,
[Exchange.faithful](../../../Examples/ContextualExchange.lean) proves that
substitution on the emitted term gives exactly the proposed quotation iff
source substitution gives that result. For actual execution, `Body.execute`
recovers the fields of the original meaning in the environment pulled back
along the substitution, preserving an arbitrary stack tail. These proofs
do not mention a parser.

## One substitution, four claims

Start with free variables `v0, v1` in introduction order, bind `v2 = v0`,
then `v3 = v2`, and select at `succ v1`. Swap the free variables. The
first right side becomes `v1`, the second stays `v2`, and the selection
reads `succ v0`. Swapping twice restores every two-variable body.

| Claim for the last selection | Fields at inputs 2 and 9 | Exact quotation and LF conversion |
|---|---|---|
| Both bindings and the free read | (4, 5) | accept |
| Capture the read with v3 | (11, 12) | reject |
| Replace last by standard | (4, 4) | reject |
| Drop the unused second binding | (4, 5) | reject |

Standard is also checked as an independent positive problem. Its fields
are (4, 4). `changed` computes the comparison for arbitrary inputs, including
the equality for the shortened program at every input. `target_rejects`
distinguishes all three altered quotations.

## Replay and trust

From the project shell run

```sh
lake build Examples.ContextualExchange
pkg=github:NixOS/nixpkgs/26f4107e47e3ad0ffd0db220469ba83b6f6d96e8#beluga
nix shell "$pkg" -c bash experiments/contextual-packets/replay.sh
```

The [driver](../../../experiments/contextual-packets/replay.sh) prints a
temporary directory containing all four inputs and logs. Inspect
`Good.bel` for the two uses of `under` and the closed zero control.
Beluga 1.1.3 applies the contextual substitution and checks the claimed
singleton type by conversion. Each negative file changes only the result
type of `exchangeLast`. The driver requires a type mismatch with the
expected free read in the diagnostics.

The [renderer](../../../experiments/contextual-packets/Exchange.lean)
reverses variable numbering for LF names. Two kernel computations compare
the entire generated positive declarations with literal expectations.
The renderer specializes the problem to the nested swap. The tests still
trust the correspondence between those strings and the intended LF
objects, the file transfer, and Beluga's implementation. They establish
neither a round trip for arbitrary strings nor adequacy of the LF
representation. A next step would be to recover a scoped object from
the LF checker's elaborated result and compare it with the original
by a proved decoding law on the common image. Even that would need an
account of how the checker exposes its result.

## Cost and decision

In the [explicit scoped solution](interaction.md) the author already has
typed indices and can reuse compiler substitution directly. LF's
[first-class substitutions](https://www.cs.mcgill.ca/~bpientka/papers/lfmtp13.pdf)
make the generic `under` proof short, with no hand-written traversal of
the continuation. They supply no packet interpretation or stack theorem.
The added common grammar and comparison take 182 and 99 Lean lines
respectively, plus 69 lines of rendering and 25 of shell replay. These
counts include controls. The extra work comes from relating the two
representations, particularly weakening, lifting and reflection of syntax.
Use LF to challenge proposed binder laws. Keep author operations on the
existing scoped interface while that interface also supplies execution.
