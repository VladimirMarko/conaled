# Choosing an index before supplying a payload

In the [projection proof experiment](graft.md), the index was already
specified. Here a declaration has an unknown expression `field(x)` of natural
number type. A second obligation asks for a term in `B(field(x))`.
At a call the author gives an argument on `n`. Under a new binder for a value
in the resulting fiber the program takes the second projection of the pair.
The new variable is available to the program and unavailable to the choice.

Try [the small file](../../../experiments/expressions/unknown/sample.need).
Removing its last line asks for the exact remaining fiber. Removing the last
two leaves an open declaration. The author can inspect one call with
`--detail red`. The expression language here has one variable, successor
and doubling. It has no implicit search over Lean terms.

## What the choice controls

[Schema](../../../experiments/expressions/unknown/Schema.lean) extends the
actual projection signature with a unary metavariable. The same open
projection can be translated before the answer arrives. `solved` recovers
the exact source expression after filling and `translate` recovers the
target quotation. `interpret` holds for any algebra on this signature,
using its induced operation on the supplied expression. These equations
compare syntax and interpretation. They do not identify proof trees.

[Sections](../../../experiments/expressions/unknown/Sections.lean) shows
that **some payload exists in the declaration context exactly when the
outer constructor is successor**. A model reads the variable and doubles
as even tags, accepts only odd tags as inhabited fibers, and validates the
old rules. This rules out arbitrary derivations at the other shapes.
For a specific `t(r)` the stricter test is syntactic equality to `succ r`,
by the separating model. Two calls of the identity on successor arguments
therefore have local solutions while no solution works in the declaration.

Contrast a pair over a parameter. Specialize
[`native`](../../../Examples/IndependentPacket.lean) to the variable m.
Each caller supplies x and a value in B(x). Projection needs no rule
producing such a value from x alone. Even sharing that input between
two uses would give only that instance. Here the author instead chooses
an expression and a payload in the declaration context, before either
substitution. `local_only` separates these contracts and `solved` applies
one solution even at different inputs.

A [payload site](../../../experiments/expressions/graft/Position.lean)
identifies one syntactic occurrence. Changing it entails no update at
another occurrence. Even identical expanded indices need not come from
one solution. In [Boundary](../../../experiments/expressions/unknown/Boundary.lean),
`clash` forces distinct reconstructions from two arguments. In contrast
`selected` follows a single offer through translation, interpretation and
the linked execution at the chosen occurrence.

Runtime agreement can hide a broken proof. Compare the two indices
`succ(double(succ x))` and `succ(succ(succ(double x)))`. Both compute
`2x + 3`. The stack programs agree after every substitution, for every
payload and stack tail. The designated payload for the former fails at the
latter. Rebuilding with the new predecessor works.

[Recover](../../../experiments/expressions/unknown/Recover.lean) gives
another way to inspect what was supplied. A family of expansions commuting
with all substitutions is determined by its value on the variable.
Even one exact expansion at a known argument determines at most one
declaration in this unary grammar. The algorithm uses the depth difference
to extract a candidate and then compares the entire reconstructed syntax
using an injective code. [Boundary](../../../experiments/expressions/unknown/Boundary.lean)
shows why the check matters. Equal depths permit a wrong operation.
Even identical expanded syntax can require incompatible choices at two
different arguments.

[Deploy](../../../experiments/expressions/unknown/Deploy.lean) specializes
the typed projection with the designated term and recovers the original
second projection. The independent-input version can precompile the argument
alone, preserving the newest value. Linking this code with the eventual
chosen machine agrees with compiling the expanded call on arbitrary stack
tails, even for unchecked input values. Only in-range payloads support
the dependent readback. No instruction count or speed advantage follows.

## Matched change

We requested GPT-6.3 Astra with high reasoning effort for three authors.
Each had up to three submissions, stopping on first success. Lean 4.35.0
(eb6cafb7290e8bd5f2937522d8d804f58f02bafc) checked the entries. Actual
model settings, token counts and elapsed times are unavailable.
Each author received one starter, a common
937-byte protocol and the same [255-byte request](../../../experiments/expressions/unknown/request).
The setter supplied the [independent check](../../../experiments/expressions/unknown/Intent.lean)
after the interfaces froze. The submission driver withheld its diagnostic
details. All reported prior exposure to a different worked example.
These are source bytes, excluding repository instructions, inherited context,
shell commands and feedback. One author per route cannot establish a ranking.

| Route | Starter → final bytes | Hand-expanded calls | Submissions |
|---|---:|---:|---:|
| [Explicit Lean](../../../experiments/expressions/unknown/ordinary/Trial.lean) | 474 → 643 | 2 | 1 |
| [Lean library](../../../experiments/expressions/unknown/library/Trial.lean) | 260 → 320 | 0 | 2 |
| [File](../../../experiments/expressions/unknown/file/trial.need) | 128 → 180 | 0 | 1 |

Explicit Lean wrote two projection proofs and a payload derivation,
repeating the predecessor for its argument and proof. One could name
that predecessor and use the existing shared projection directly.
The library packages this idiom in `install`. Its starter alone gave no
example of the successor constructor. The author tried `.succ`, then
corrected four uses to `.successor`. This is a discovery cost confounded
by example selection. The file author replaced `auto` by an explicit
payload, repeating the predecessor. Keeping `auto` instead took 163 bytes
and generated the identical 469-byte Lean source. This last comparison
is an additional replay.

Each accepted submission compiled the entry and checked intent separately.
The file route also ran Lean once before emitting the entry. The rejected
Lean submission stopped before intent. All used prebuilt support.

All routes imported Offer. Above the earlier graft modules, the five
shared modules Sections, Schema, Recover, Deploy and Offer comprised
316 lines (12,435 bytes), including laws beyond what installation alone
needs. The file route also required a 94-line reader using the existing
Forms and packet readers. The released reader has 97 lines. Intent added
13 common lines. These counts describe maintained source, excluding the
trial harness and separate controls. They measure neither preparation
time nor the cost of a minimum implementation.

The independent check pins the plan, side, predecessor, expanded expressions
and values 13 and 19 at input 2. Switching review to ash alone typechecks
and fails that check. Keep the selection visible. Neither choice of notation
nor explicit repetition ensures intent.

## Replay

Run `bash experiments/expressions/unknown/replay.sh` at the repository root.
In the printed directory with the project Lean environment and the directory
prepended to `LEAN_PATH`, run
`python3 -B offer.py sample.need --detail red`.
After the trial we reserved usage errors for exit 1 and help for exit 0.
Exit 2 indicates an open requirement after checking the generated family
or obligation. Exit 0 indicates a checked completion. Exit 1 indicates
a rejected file or failed check. The optional revision is a byte digest,
valid for fixed support. Lean checks generated declarations. Parsing,
the choice of what to display and the mapping from names to slots remain
outside that guarantee.

Use the library operation when the payload is designated. Keep the ordinary
independent input for arbitrary inhabitants. The file adds a way to inspect
an incomplete choice and name one call. This trial gives no reason to
require either the file or a built-in solver.
