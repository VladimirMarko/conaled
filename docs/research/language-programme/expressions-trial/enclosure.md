# Enclosure author

Keep dependent functions and application for another trial. Use direct
Lean for production. The strongest evidence is that a new argument
survived abstracting over the interpretations, their relation and
preservation, with no change to the concrete conclusions.

## What checked

In `enclosure.forms` I wrote two programs and five proofs from scratch.
For programs p and q agreeing at every rational, `common` chooses q's
point result at x. Given a box b containing x, it transports p's
enclosure along agreement at x and pairs it with q's enclosure. Thus
both boxes contain the **same** answer. No claim requires a point in
an empty box. Specializing to x + −x and literal zero uses Lean's
definitional equality to accept `cancel` directly. No points were sampled.

On [−1,1], negation retains the range, addition doubles it to [−2,2],
and the literal gives [0,0]. Both outputs and their inequality checked
by `compute` (Lean's `decide +kernel` with derived interval decidable
equality). Changing only the inequality to equality failed with a
stuck reduction at generated line 57. That diagnostic and the ensuing
print with `sorryAx` prove nothing. The successful inequality is the
refutation. No repair to the original was needed.

In `parameters.forms` I then replaced point, image, inside and enclose
in the proof by dependent parameters and supplied all four at the call.
The general theorem printed no axiom dependencies. Its specialization
and all five original proofs reported only propext, Classical.choice
and Quot.sound. This checks reusable reasoning on fixed carriers.
It assumes preservation and derives the joint consequence.

## Cost and boundary

The first file used 20 imports and 1,035 bytes (22 lines), emitting
6,651 bytes. Generalizing took six extra lines and 249 bytes. No new
host code. The substantial setup in Examples/ExpressionLibrary.lean
(lines 48–68) supplies unary syntax, environments, compiler correctness,
cancellation and named test boxes. Applications/Intervals/Arithmetic.lean
already proves primitive correctness and lifts it via `compile_contains`.
Its separate endpoint counterexample was never cited in my proof.

Direct Lean can use the same API with conjunction introduction and
equality substitution. Here `pair` repeats both propositions, and
`along` repeats the type and endpoints. Lean still performs conversion
and decision instance synthesis. This comparison is by inspection.
Unlike the selected routes in the shared-path trial, I could define
the comparison itself, but replay checks emitted Lean against bytes
and existing imports. I have no source semantics theorem or audit.

Keep interval operations and preservation proofs in libraries. Next,
try the same argument unchanged at a second set of carriers, with
one library export for a type universe and a direct Lean control.
The current exports provide Truth for propositions but no corresponding
name for Type to bind arbitrary carriers. Measure repeated arguments,
conversion failures and new adapters before adding inference or syntax.

## Reproduction

Independent first attempt on f9bb8b67, Lean 4.35.0, existing build,
default limits. I read the brief, finite example, translator, library,
interval and path controls and prior shared trial summary. No prior
work on this solution or peer drafts. Model configuration unavailable.
Run in the project shell with work pointing to these inputs.

```bash
python3 scripts/forms.py emit "$work/enclosure.forms" > "$work/New.lean"
python3 scripts/forms.py replay "$work/enclosure.forms" "$work/New.lean"
sed 's/(Different Box/(Equal Box/' "$work/enclosure.forms" > "$work/false.forms"
python3 scripts/forms.py check "$work/false.forms"  # expected exit 1
python3 scripts/forms.py check "$work/parameters.forms"
```

Replay and the two checks each took about 1.5 seconds once on this
machine. These are isolated checks, with no rebuild or timing comparison.
