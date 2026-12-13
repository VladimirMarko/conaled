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

## Mixed selections and key erasures

[Selection](../../Applications/QuantumSemantics/Selection.lean) and
[Erasure](../../Applications/QuantumSemantics/Erasure.lean) extend the
same encoder after A has been discarded. The comparison is with the
[secret-sharing discussion and supplementary proof of perfect encryption](https://arxiv.org/pdf/2501.02757v3)
in Yamaguchi and Kempf. Here m > 1. The observer is specified by the
individual physical registers it holds. The guarantees concern exact
finite recovery and input dependence. They give no asymptotic capacity bound.

Use zero-based labels. A split is an equivalence from a retained index
and a hidden index to (S,K). Apply `Channel.discard` to that split.
`marginal_entry` sums the diagonal over the hidden index. For arbitrary
subsets, `subsetSplit` orders signals first and noise second, each indexed
by the corresponding subtype of labels. The following splits use convenient
orders for particular observers.

* **A complete pair and at least one member of every other pair.**
  Choose the complete label j. Number the remaining labels in increasing
  order skipping j. At each of those labels a true choice retains S and a
  false choice retains N. Put those registers in their original positions
  in the key word. For an even number of true choices, output Sⱼ first
  and put Nⱼ in the key. For an odd number reverse those two roles.
  Each exchange transposes a Pauli factor in the prepared vector.
  Only XZ is skew, so balancing the exchanges cancels every sign.
  `selection_run` identifies the resulting channel with the original
  selected-signal channel. `mixed_recovery` therefore uses its fixed
  decoder on every joint input. `superset_recovery` first discards any
  additional halves, indexed by a subset of the remaining positions.
  These are the paper's authorized sets and their supersets.
* **A whole pair missing.** Trace out both registers at the absent label.
  Bell orthogonality removes cross terms. Tracing A leaves only the input
  trace in the mixture on the other m−1 pairs. `missing_pair` and
  `missing_subsets` give privacy for that entire observer and any further
  restriction. Losing an unrelated noise bit from one signal and the key
  is such a restriction, as formalized by `unrelated_constant`.
* **Exactly one member of every pair.** Order the retained word by label.
  With an even number of signals this has the same constant marginal as
  the all-noise observer, one of the paper's unauthorized sets.
  With an odd number, one uncancelled transpose changes the XZ coefficient
  in the encoder expansion. `flipped_gram` and `odd_exchange` calculate the
  resulting marginal. For even m it is again constant. For odd m and a
  normalized input ρ it is
  `2^(-m) (I + (ρ₀₁ − ρ₁₀) ((XZ)^{⊗m})ᵀ)`.
  Thus the sole input statistic is the Pauli-Y expectation
  `i(ρ₀₁ − ρ₁₀)`. The effect in `partner_readout` perfectly distinguishes
  the Y eigenstates after losing the selected signal's partner. Both Z
  basis inputs still give identical outputs. This collision precludes
  exact universal recovery even by unrestricted postprocessing.

[QuantumAccess](../../Examples/QuantumAccess.lean) checks the physical
order N₀, S₀, S₁, N₂ and Bell recovery, both erasure types and the parity
distinction. The three-pair observer S₀, N₁, N₂ also shows why separate
secrecy of S₀ and of the key cannot imply joint secrecy.

## Classification from label sets

For m > 1 pass the retained signal and noise labels directly to
[`classify`](../../Applications/QuantumSemantics/Access.lean).
The result determines the following exhaustive alternatives, with the
corresponding theorems in `classify_spec` and both directions in `classify_iff`.

| Labels held | Guarantee |
| --- | --- |
| Every label covered, at least one complete pair | Exact recovery by one physical decoder with arbitrary finite reference |
| Any label missed | Perfect privacy |
| Exactly one per label, odd width and odd number of signals | Precisely the classical Y statistic |
| All other one-per-label selections | Perfect privacy |

The first two rows include the authorized and missing-pair sets in the
paper's secret-sharing discussion. The last row includes the all-noise
observer. The intermediate row distinguishes loss of universal recovery
from secrecy. Adding registers preserves recovery. Discarding registers
preserves privacy.

[Registers](../../Applications/QuantumSemantics/Registers.lean) compares
each physical split with the canonical signal-first order. Coordinate
independence yields separate permutations of the visible and hidden
registers. Only the visible permutation remains after the trace, also on
off-diagonal reference blocks. [LabeledAccess](../../Examples/LabeledAccess.lean)
checks both parities, multiple choices of complete pair and a missing label.

## Erasure across independent uses

[MeasurePrepare](../../Applications/QuantumSemantics/MeasurePrepare.lean)
proves the forward implication from the measure-and-prepare form to
entanglement breaking in [Horodecki, Shor and Ruskai, Theorem 4](https://arxiv.org/pdf/quant-ph/0302031).
A finite family of positive effects sums to the identity. Each outcome
selects a positive output of trace one. On a joint input, the reference
factor of each summand is the unnormalized conditional operator. Its
positivity follows by compressing the tensor product of the joint input
with the transposed effect. Zero-weight outcomes require no division.

[ErasureChannel](../../Applications/QuantumSemantics/ErasureChannel.lean)
instantiates this form. A constant channel uses the identity effect and
prepares its response to the zero basis state. For odd-width partner
loss, measure Y and prepare the responses to its two eigenstates.
`y_reference` proves this equality with any finite reference present.
`read_prepared` recovers the classical outcome with the parity effect.

Parallel products preserve this form on arbitrary inputs by equality on
matrix units. Preprocessing pulls the effects back through the channel.
Postprocessing acts on each prepared state. In `batch k`, k+1 copies of
one channel are used independently. Each side can use an arbitrary joint
channel. Only the batch connects them, excluding bypass wires and
preshared entanglement. The external reference remains untouched.

[EntanglementLoss](../../Examples/EntanglementLoss.lean) checks both
erasures against a Bell input. Every finite sum of positive product
operators has positive partial transpose. The Bell partial transpose
has negative quadratic form on the antisymmetric vector. Thus even
joint coding cannot exactly transmit this state through any positive
finite number of these uses. With the full key, the same Bell state
is recovered exactly. This establishes no asymptotic rate.
