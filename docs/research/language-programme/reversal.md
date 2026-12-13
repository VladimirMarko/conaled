# What can all compiled programs tell us about one primitive?

[Issue #905](https://github.com/VladimirMarko/conaled/issues/905) tests
a converse to [FirstOrderCompiler.compile_sound](../../../FirstOrder.lean).
Fix the target operations K, a base carrier B and an observation D of
target arrows as functions on values. Choose a proposed interpretation m
of the source primitives. Ask about equality on every input, including
every environment for an open term of any result type.

**With the other denotation laws in place, universal correctness and
the primitive equation are equivalent.** Without compatibility with
composition, even a backend with ordinary function composition can
defeat the converse.

## What the base supplies

[correct_iff_primitive](../../../SquareKit/FirstOrderReversal.lean) uses the
existing `Sound` interface to fix D and its compatibility with identity,
composition, terminal maps, both projections and pairing. Its reference
interpretation can always be chosen as `p ↦ D (K.primitive p)`, making the
reference primitive law reflexive. The tested interpretation m is a
separate parameter. No correctness of K for m is assumed.

Given the primitive equation for m, replace that field and apply
`compile_sound`. For the reverse direction use a singleton context [a]
and environment ((), x), for arbitrary x of type a. Two terms suffice.

1. Compiling the newest variable gives the second projection. Universal
   correctness therefore tells us its observation returns x.
2. Applying p to that variable compiles to the primitive after the second
   projection. Correctness gives m(p)(x) for this composite. To recover
   D of the primitive alone we need to relate observation of this
   composite to composition of the observations.

In fact, conditional on universal correctness, this restricted law
`ProbeCommutes` is equivalent to the primitive equation by
`Correct.primitive_iff_probe`. The reverse argument uses no separate
projection, pairing or identity assumptions. This does not establish that
the same restricted law suffices to prove correctness of all terms from
the primitive equations.

[flag_stack_iff](../../../Examples/FirstOrderReversal.lean) transfers
the result to the [flag vocabulary](flag.md) and actual stack execution.
The forward test uses the empty tail. The converse preserves every typed
tail. A swapped multiplexer fails on flag zero with alternatives 0 and 1.
The theorem ranges over all terms in the vocabulary. Success on the packet
policies alone would give a weaker premise.

## Two checked counterexamples

The [examples](../../../Examples/FirstOrderReversal.lean) use one successor
primitive. In each namespace `retained` checks every other structural
equation for arbitrary arrows. `all_terms` checks all programs.
`bad_primitive` observes zero where successor should give one.
`bad_probe` rules out precisely the restricted composition law.

* **Tagged.** A marked arrow stores successor but hides a scalar result.
  Composition runs the stored functions and clears the mark. Pairing
  stores the pair of observations, preserving the pair equation even on
  marked inputs. Using the stored functions for pairing would break a
  second law, the problem in the [initial sketch](foundations.md).
  Every compiled term has a clear mark and the correct stored function.
  In particular, every primitive application runs through composition.
  These raw target operations need not obey the category unit laws.
* **Functions.** Keep the existing
  [ordinary function target](../../../SquareKit/ListFoldCompiler.lean).
  Change only D. When the domain is the bare scalar, ignore the function
  and put its input into every scalar output position. Otherwise evaluate
  normally. This preserves identity and pairing. Every compiled arrow
  starts at a context, represented by unit or a product. Such arrows are
  observed normally. The primitive alone starts at the bare scalar.

For [#290](https://github.com/VladimirMarko/conaled/issues/290) this
suggests a test for proposed theory interfaces. Identify the actual
observations of a client, exhibit probes recovering a local equation and
check which comparison law lets the probes reach the operation. Where a
domain is missing, proof transport needs additional evidence. The
counterexamples concern a raw target with a chosen observation. They
cannot refute a theorem assuming D already acts functorially.

## Two different foundational questions

These are Lean theorems about necessity relative to stated hypotheses.
They do not compute the strength of an arithmetic subsystem or settle
consistency. [The monitor proposal](monitor.md) gives a separate candidate
for reverse mathematics over RCA₀, including uniform coding obligations.
[#910](https://github.com/VladimirMarko/conaled/issues/910) tracks the
structural reductions and the distinction between host proofs and the
weak-base argument.
