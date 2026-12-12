# Encrypted cloning with a shared key

[The examples](../../Examples/EncryptedCloning.lean) use the exact finite
protocol of [Yamaguchi and Kempf, equations 1–8](https://arxiv.org/pdf/2501.02757v3)
and [Yamaguchi et al., Methods equations 1–3 and experiments 2–4](https://arxiv.org/pdf/2602.10695v1).
They include an unknown qubit, a normalized nonproduct Bell vector, two
simultaneously encrypted halves, and a three-level tree.

## Foundations and scope

At the #800 baseline, QuantumSemantics provided subnormalized complex states,
two-sided gates, complete square measurements and same-register programs.
Mathlib supplies rectangular matrices, positivity, adjoints, Kronecker products
and finite sums. Neither the existing program semantics nor the pinned matrix
API supplied the required changing-register channel with recovery laws.
[Channel](../../Applications/QuantumSemantics/Channel.lean) supplies this part
of [#524](https://github.com/VladimirMarko/conaled/issues/524). An environment
indexes rectangular Kraus operators with a completeness equation. Resolving
a product index in a dilation implements partial trace. Extension tensors
each operator with the identity on a finite right reference. Hence state and
trace preservation apply at every extension, even to correlated inputs.
A reference block may itself be nonpositive. Recovery holds on all matrices.

[Copy](../../Applications/QuantumSemantics/Copy.lean) supplies the pure-state
obstruction and basis-label isometry needed from
[#764](https://github.com/VladimirMarko/conaled/issues/764). The remaining
program, clean-ancilla, broadcasting and language obligations stay with
those owners. This client introduces no new general preservation family for
[#235](https://github.com/VladimirMarko/conaled/issues/235).

## Register and phase conventions

Write m for the number of Bell pairs. Bits are Fin 2. Words are functions
from Fin m to bits, with no endianness convention. Rows are outputs.
The full register is ((A,S),K), with S and K both words. Each prepared pair
has amplitudes 1/√2 at 00 and 11 and zero elsewhere. Consequently
`prepare` has entry 2^(-m/2) U[(a,s),(b,k)] for output ((a,s),k) and
input b. The equal signal and noise strings in the initial state eliminate
the sum over initial signals. Only A and S undergo U. The channel
`encode` discards A. The observer `selectSignal j` keeps (Sⱼ,K).

[Encryption](../../Applications/QuantumSemantics/Encryption.lean) uses
(I − iP)/√2 for each quarter turn, Z first and X second. In equation 6
the real representatives I, X, XZ, Z give coefficients (1,−i,−1,−i)/2.
Indeed XZ = −iY on every factor, including A. The decoder uses the
entrywise conjugate of the encoder with indices rearranged. For signal j,
`reshuffle` identifies the rearrangement with a Bell basis change and a
controlled operation. Exchanging the two output Bell indices transposes
the local representative. Only XZ changes sign. Thus the decoder has the
real-representative coefficients (1,i,1,i) on the Bell projectors with
the corresponding real operator on each of the m−1 remaining key bits.
Equivalently, the paper's Y coefficient −i^(m+1) is multiplied by
(−i)^(m−1) from the transposed Y factors. The phase of a Bell vector
cancels in its projector.

## What a decoder retains

[Recovery](../../Applications/QuantumSemantics/Recovery.lean) proves
`selected_recovery` for a fixed choice independent of the state.
The unitary needs exactly one signal and the entire shared key. Before
the final trace, `residual` factors the amplitude into the identity on
the recovered qubit and a fixed maximally entangled vector between the
key and the hidden word (A in slot j, other signals elsewhere).
One could undo a unitary while still holding its outputs.
`no_two_outputs` instead rules out any fixed finite channel on the encoded
register producing two retained exact product copies for a family with
two pure rays of squared overlap strictly between zero and one. Arbitrary
discarded environments are allowed. The proof pulls back the projector onto
one target pair. Its acceptance on the other input must be at least the
squared overlap, while perfect copying would square that number again.

The combined protocol requires m > 1. Recovery alone also works at m = 1.
For `signal_private`, a *different* port is needed so the chosen signal
lies in its hidden word. The proof traces the rest of that word.
`encoded_key` traces all signals. These observers see the maximally mixed
operator scaled by input trace. No general coalition secrecy follows.
Equal Z measurement statistics still allow distinct recovered states.

## Composition and cost

[Iteration](../../Applications/QuantumSemantics/Iteration.lean) treats a
local reference branch as an unnormalized conjugation. The equality of
outcome-indexed functions includes zero-probability branches. Serial and
parallel recovery preserve the entire joint input.

For even m, transposition on all signal factors fixes their tensor power,
including the skew representative. This permits retaining A as a further
encrypted output. A tree node has m+1 children. The Lean parameter n in
`tree` counts m−1, and depth d is the experiment's iteration index plus one.
`whole` applies the same complete tree isometry for every path.
`selectTree` reads the path root first, retaining each node's key,
tracing the unselected subtrees, and recurring on the chosen subtree.
`layer_swap` and `slice` identify the selected rows of the full isometry.
`trace_forest` cancels the sibling isometry by summing its coherent
amplitudes. `tree_marginal` proves that this partial trace of the
common output agrees with stacking one key per level, including an
arbitrary finite reference. `unwind` decodes from the leaf to the root.

Count one encoder call and m fresh Bell pairs per internal node, one
decoder per traversed edge, free register permutations and no qubit reuse.
There are (m+1)^d leaves and one fewer allocated key bits than leaves.
With a one-qubit reference the total width is twice the leaf count.
A path uses md key bits. These are logical counts. The experiments'
transpiled gates, fidelity and hardware noise supply no theorem premises.
