# How many registers can an interrupted computation forget?

Start from the [packet machine](packet-resume.md). After loading a letter,
can we replace the stored word by its phase before consuming the letter?
What if the input is an arithmetic edit, or the caller wants the mixed
part of a derivative?

Run `lake build Examples.PacketScale Examples.PacketTangent` in the
development shell. No search or generated table is required.

## One local equation

[FoldTransport](../../Applications/Progress/FoldTransport.lean) asks for

    f (u s a) = v (f s) a

for all source registers s and letters a. Map both ready and loaded
registers by f. Keep the pending letter, tail and physical clock. Reading,
stopping and staying stopped commute by definition. Applying the loaded
letter uses the equation. Iteration and the existing cuts law give
`transport` for **every** list of budgets, including zero and excess fuel.
A list of n pending letters from ready needs 2n + 1 ticks to deliver.
There is no assumption about cost inside one action or interruption
inside a primitive. Changing the clock requires another argument, as
with [prepayment](packet-resume.md).

[PacketScale](../../Examples/PacketScale.lean) gives three instances.

* `packet` uses the installed branch code and the old `PacketResume.letter`.
  A word goes to its phase, with the unread bits unchanged. This supports
  the selected policy. It cannot restore arbitrary consumed bits.
* `history` sends x to (x, x³). Each edit u takes x to x + su. The other
  machine advances the input and updates the saved cube using the actual
  stack output. The compiler's update theorem supplies the letter law.
  This comparison covers initialized states, including loaded ones.
  Corrupt pairs are outside the image.
* `three_states` sends an input modulo nine to its residue modulo three.
  An exact edit adds its residue. `pasted` compares the compiled pair
  machine directly with this cheaper machine. At a pause compare the
  residue of the retained input and the exact remaining work. On delivery
  compare the saved cube with the cube of a lift of the residue.

## Calculate the observable register

Suppose the caller can add any d and read the cube. Put a = x − y.
Two tests suffice. At d = −y equality forces a³ = 0. At d = 1 − y
it then forces 3a(1+a) = 0. Multiply by 1−a to obtain 3a = 0.
Conversely the difference for any d is

    a³ + 3a(y+d)(x+d).

`two` and `periods` use only commutative ring laws. Any finite sequence
of exact additions has a single total edit, and every single edit is
allowed. The result therefore applies at every future read. Restricting
the alphabet could weaken the test.

With no zero divisors, the future observer forces equality of inputs.
This is an information bound. It does not force a second register
holding the cube. Modulo seven, 1 and 2 both cube to 1, yet adding 1
gives cubes 1 and 6. `collision` excludes **any** updater from the old
cube and edit alone. Modulo nine, `future_key` reduces the two equations
to equality modulo three. All three keys occur (`key_onto`). Merging
two of them loses an allowed read. For execution, `decodeKey` explicitly
chooses the least nonnegative lift and `read_key` checks it. A section
does not recover the original input, as 0 and 3 show. The loaded example
starts at 8 with edits 2 and 4. After budgets 1,0,2 it retains 1 and
the loaded 4. Two more ticks deliver key 2.

## What one compilation buys

The term binds p = x·x and returns p·x. All three handlers run the same
code. At x = 2 and u = 1 the old answer is 8. `measured` checks these
integer runs. The arithmetic columns count source operations for the
two product changes, before any simplification.

| Handler | Change | Stack instructions | Change multiplications | Change additions |
|---|---:|---:|---:|---:|
| Tangent | 12 | 28 | 4 | 2 |
| Exact | 19 | 28 | 6 | 4 |
| General at scale 2 | 28 | 28 | 8 | 4 |

Each also computes the old value with two multiplications. Counts exclude
compilation, initialization and applying the changes to the two saved
registers (two more products and two sums as written). Keeping the old
cube here demonstrates the update law. For this observer, storing x
and cubing only at delivery avoids the stack run on each edit. The
three-state version needs one residue conversion and addition per edit,
then a lift and cube. These counts say nothing about allocation.

`exact_run` identifies the unit handler with the ordinary ring compiler.
`scale` gives 3x²u + 3sxu² + s²u³ without division. Over the reals,
`interpreted` relates it to the [rectangle](independent-scale.md) step.
At nonzero scale the quotient is legitimate. At zero **every** proposed
change satisfies the update equation, including zero at (2,1).
`tangent` uses [analytic compiler correctness](scaled-compiler.md),
and `formula` differentiates the smooth cubic independently.
`repeated` gives 3x²w + 6xvu for the mixed component in directions
(u,v,w) at scales (0,0). At scales (2,2), base and first directions
zero and w = 1, the mixed component is 16 while one step gives 4.
This rejects a uniform fixed-scale vertical law, consistent with
`Examples.ScaledChange.vertical_iff` for the square.

## A stronger observer outside executable arithmetic

[PacketTangent](../../Examples/PacketTangent.lean) uses the same tangent
handler with dual numbers as scalars. `stage` identifies its packed
output with the twice prolonged cubic on the real probe.
`analytic` checks the mixed output against the repeated derivative.
The [stage](tangent-stages.md) supplies the dual smooth structure and
the geometric action. The algebra homomorphism forgetting the mixed
coefficient preserves multiplication. That is all `projects` needs
after `twice_eq`. It gives another instance of the physical cut law
for repeated cubes (`iterate_axes`). Real probes here are mathematical
objects. No native execution cost is claimed.

The reverse explanation fails even on the specified vertical families.
At base 1 with first directions 1 and 0, mixed inputs 0 and 1 have the
same axes. The resulting mixed outputs are 0 and 3. `lost` rules out
any function of the output axes that recovers this coefficient.

Likewise [regular transport](regular-transport.md) transports predicate
inclusion via inverse image. Local existence uses the adjunction and
preservation of monos. This selects no global representative.
[Thick descent](thick-descent.md) has a two-way comparison because it
also carries transition data, with local presentation and effective
descent. Dropping the mixed coordinate supplies none of that evidence.

Reuse the one-letter law and physical iteration proof. Authors still
choose the observations, supply effective operations or lifts, and prove
the local algebra or analytic hypotheses. The cubic calculation derives
the equality a storage choice must implement. It neither enumerates
implementations nor chooses one by running time.
