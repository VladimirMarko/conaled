# Combining two independently authored extensions

[Trial #903](https://github.com/VladimirMarko/conaled/issues/903)
adds a packet-valued let and a new choice of packet element. Both authors
proved their rules locally. They fit together without a new proof specific
to their interaction. **Keep the local proofs and the typed first-order
target.** Retain an explicit syntax when a client needs to inspect or
induct on the whole source program.

## What changed at the point of use?

Give the free variable y the value 2 and a nearer variable z the value 9.
Substitute y for x in `let y = double x in packet (succ x)`. The local
binder happens to use the same name. The body should ignore it. With the
ordinary constructor the index and value are both 4. The new constructor
keeps the index k and chooses k+1 in Fin (k+2).

| Which variable the body reads | Ordinary | New |
|---|---|---|
| Original free y | (4,4) | (4,5) |
| Local y, accidentally captured | (6,6) | (6,7) |

[The integration](../../../Examples/PacketInteraction.lean) checks the
resolved tree, including the unused binder, with de Bruijn variables.
It starts from scoped syntax. It cannot certify resolution of a source
string. `integrated` checks the two intended uses and two capture controls
at arbitrary y and z. Reversing two substitutions also changes the new
packet, from (7,8) to (8,9) at the sample input.

## What was independent?

The [brief](challenge/brief.md) and the first 65 lines of
[OpenPacket](../../../Examples/OpenPacket.lean) were frozen before
dispatch at the indicated source revision. Check the digest with
`head -n 65 Examples/OpenPacket.lean | sha256sum`. The interface exposes
a packet meaning in every environment, a typed target tree and agreement
under evaluation. Its compiler theorem preserves arbitrary stack tails.

Three fresh agent contexts received different assignments without the
other briefs or proposed combination. They shared the repository, its
guidance and previous examples. The coordinator chose the combined
observations in advance and checked the direct grammar before reading
the trial files. These are independent changes within one prior design.
They do not establish diversity of training or general author productivity.

The initial reports below retain trial-local file names and line numbers.
The Lean experiments originally called `Trial.lean` are integrated under
the names below. The private incremental logs are unnecessary for replay.
The one common helper now follows the frozen prefix. No change to the
compiler, its syntax, or the shared trial contract was needed.

* [Binding report](challenge/binder.md) and [PacketBinder](../../../Examples/PacketBinder.lean).
  The local operation adds a let to the tree. Its correctness proof
  instantiates the body proof in the extended environment. The author also
  supplied a direct proof without the wrapper. Inlining preserves meaning
  while losing the requested tree.
* [Choice report](challenge/variant.md) and [PacketVariant](../../../Examples/PacketVariant.lean).
  Constructing the new packet needs the last finite element, one
  quotation and a correctness proof by reduction. Copying the index
  instead fails in every environment. Selective inlining for nonvariables
  preserves meaning and breaks exact commutation with substitution.
* [Contextual LF report](challenge/lf.md) and [Packets.bel](../../../experiments/contextual-packets/Packets.bel).
  Integration added the LF constructor `lastPacket` and two final step
  checks. All earlier substitution proofs still check. See below to
  reproduce the deliberately captured variant.

## Where the proofs went

Both Lean authors independently proved the same implication. If two
targets are equal, evaluate them and recover the packet from their fields.
Correctness gives equality of meanings at every environment. Function
extensionality and proof irrelevance then give equality of programs.
We kept one implementation as `Program.eq_of_target_eq`. Both local
substitution proofs reduce to applying it to reflexivity. Such an argument
would fail for a target that retained only the index. Conversely, equal
meanings alone cannot recover the tree.

The [closed comparison](../../../Examples/PacketInteraction.lean) gives
each constructor a clause in the syntax, semantics, emitter and substitution.
It checks compilation, substitution on target trees, substitution on
selected meanings and composition by separate inductions. The binding
case for meanings needs the environment action of the lifted substitution.
The [context library](contexts.md) had already proved that law.

For the modular comparison, `Tree.assemble` dispatches to the three
local rules. Its proof of substitution uses just the local results and
the induction hypothesis for the body. There is still one case per
constructor in the dispatcher. `Tree.check` compares with the independently
defined closed reference on **every** tree, including nested bindings.
The assembly inherits the stack proof unchanged. The direct controls
in both trials also use the existing compiler theorem. The gain is a
reusable proof about an operation, without a new compiler proof or a
demonstrated reduction in total author time.

The experiment borrows the idea of controlling which constructors may
be extended from [Michaelson, Nadathur and Van Wyk](https://arxiv.org/abs/2312.14374).
It checks a small Lean dispatcher. It does not implement their modular
proof system. `Variant.overwrite` assigns the new behavior to the old
constructor. It executes correctly for its own meaning and commutes
with substitution. `overwrite_fails` proves it disagrees with the old
branch. Reserve dispatch on old constructors to the host and require
local stability for the new branch.

**Typing and quotation.** The Lean target is an actual typed first-order
tree. The dependent packet is checked at the semantic boundary.
`no_old_derivation` proves that the earlier closed packet fragment
cannot select the new element at the specified expression. After dropping
the unused binder, `native_routes` recovers the two executions via the
[original](README.md) and [independent-input](selection.md) clients.
The latter's native typing and quotation still have a free payload
slot. The comparison does not turn the new rule into a native dependent
derivation or produce a native quotation for arbitrary lets.

**Unused extension and guards.** The two constructor cases alone could
miss an implementation that always recomputes the last element.
`unused_input` weakens the independent target under an actual let and
compares stack recovery for every raw payload. `supplied_replay` recovers
any legal choice. At index 6 the example keeps 1 even though the fresh
binder holds 4 and the last choice is 7. This target-level control uses
the same input as the [guarded lift](guarded-choices.md), outside the
two fixed constructors.

LF `swap` exchanges two independent index variables legally.
[GuardedChoices.reject_swap](../../../Examples/ChoiceSubstitution.lean)
exchanges two simply typed slots too, but a legal point then violates
the second guard. Scope alone cannot admit that map. Capture in the
table instead changes which variable is read within a well-scoped
program, even when there are no guards.

**Contextual LF.** Compare [Cave and Pientka](https://www.cs.mcgill.ca/~bpientka/papers/lfmtp13.pdf)
on first-class substitutions. Beluga checks weakening and extension of
a simultaneous substitution by conversion on open objects. The author
writes the lift and the beta rule, and avoids writing the recursive
substitution traversal. The combined step tests still distinguish the
two constructor names. The LF trial has no interpretation of the finite
element, arithmetic or machine. Lean's frozen arithmetic vocabulary
also lacks the LF trial's zero. There is no verified translation between
these checkers. Changing only the interpretation of a constructor would
leave the LF substitution checks untouched.

## Replay and costs

Build with `lake build Examples.PacketInteraction`. Pass this to
`lake env lean -EhasSorry --stdin` from the repository root.

```lean
import Examples.PacketInteraction
open SquareKit.PacketInteraction
#eval [readFields (unused .host) 2 9, readFields (unused .extra) 2 9,
       readFields (captured .host) 2 9, readFields (captured .extra) 2 9]
#print axioms Tree.assemble_subst
#print axioms Tree.check
#print axioms Tree.execute
#print axioms native_routes
```

The four results are the table entries. The three tree proofs use
`propext` and `Quot.sound`. The existing native route also brings
`Classical.choice`. Single samples with built imports on Lean 4.35.0
using `lake env lean -EhasSorry -j1 -Dprofiler=true -Dprofiler.threshold=0`
and each source file give the following summary counters.

| Integrated source | Elaboration | Type checking |
|---|---:|---:|
| OpenPacket, including the common helper | 34.3 ms | 8.23 ms |
| PacketBinder with direct control | 33.9 ms | 12.2 ms |
| PacketVariant with negative controls | 89.1 ms | 21.8 ms |
| PacketInteraction including the closed comparison | 158 ms | 57 ms |

The last row covers more obligations than a single author change.
The numbers exclude imports and measure no editing or discovery time.

The LF experiment runs separately with the repository's Nixpkgs revision
and Beluga 1.1.3. The second invocation should reject the step that
mentions bound z in place of free x.

```sh
src=experiments/contextual-packets/Packets.bel
pkg=github:NixOS/nixpkgs/26f4107e47e3ad0ffd0db220469ba83b6f6d96e8#beluga
nix shell "$pkg" -c beluga "$src"
bad=$(mktemp -d)/Captured.bel
sed '69s/twice x/twice z/' "$src" > "$bad"
nix shell "$pkg" -c beluga "$bad"
```

**Next discriminator.** Try a tagless-final program with separate
evaluation and quotation interpreters. Ask an independent author to
distinguish the inlined program from the retained let by adding a third
interpreter after both operations are frozen. Require the same output,
different quotations and a checkable link to the stack. This experiment
has yet to test whether that organization helps an unforeseen interpreter.
