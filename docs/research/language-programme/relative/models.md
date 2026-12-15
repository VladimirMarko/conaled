# What the lawful models determine

For [#1052](https://github.com/VladimirMarko/conaled/issues/1052) I recommend
the semantic quotient for classification and a separately supplied executable
model or explicit term for compilation. Keep the law-free `recover`.
The main reason is that **even a sound selector without any promise about
normal forms would decide arbitrary propositions** if provided uniformly for
all indexed theories and all natural requests.

## The free model

At `318db2b4`, take `P : Ty → Ty → Type`, `I : Type`, `E : I → Equation P`.
Use `Equation.Model E` from `SquareKit/FirstOrderEvidence.lean`. Its carriers
are in `Type`. The model type and the family of requests
`(M : Model E) → Val M.carrier a → Val M.carrier b` live in `Type 1`.
Use all `Representation.Preserves` maps between these models.

For each Γ quotient `Code P Γ` by equality of evaluation in every such
model at every environment. Despite this quantification the relation is in
`Prop` and the quotient F in `Type`. Here is a paper construction.

1. For each model and environment descend `read` to F. These evaluations
   jointly separate F by quotient induction and `Quotient.sound`. They
   separate `Val F t` by induction on t, including unit.
2. Descend `syntaxOp` from `SquareKit/FirstOrderRepresentation.lean` by
   lifting through each input leaf, projecting the output to quotient
   leaves. Independence follows by joint separation and `evaluation`.
   Products are finite. One can curry the lift or first prove that
   `Val F t` is equivalent to the quotient of structured inputs by
   componentwise equality of classes. No section is needed.
3. Each descended evaluation is a homomorphism. Apply graph preservation
   to both sides of each axiom at **arbitrary** F-environments. They agree
   under every evaluation by `Equation.Holds`, hence in F. This avoids
   assuming F lawful while constructing it. The generic environment
   exposes variables and takes classes. Evaluation there gives each
   base term's class by separation. Consequently homomorphisms out of F
   are determined by the images of the variables.
4. Apply the request to this model in Γ = `[a]` at the generic input.
   Naturality along evaluations identifies the resulting structured
   class with the request everywhere. Conversely `natural_realize`
   restricts to lawful models. Quotient induction into `Prop` on the
   finitely many output leaves and `assemble` give a single implementing
   term existentially, unique up to agreement. Product reconstruction
   already changes syntax in `Examples/FirstOrderRepresentation.lean`.

This argument uses semantic equality. `Equation.sound` goes from a proof
tree to validity. Recovering a selected tree would require further work,
including accounting for product eta and uniqueness at unit.

## Why selection matters

For an arbitrary proposition p index the equation equating two constants
by `PLift p`. Both constant requests are natural. Evaluate their selected
terms in raw Bool with distinct constants. If p holds, the requests are
equal by function extensionality, hence their selected results agree.
Conversely Bool modulo `i = j ∨ p` is always lawful. Its quotient map
preserves constants. Agreement in raw Bool therefore yields equal classes
of the two constants by term preservation and selector correctness, giving
p. Boolean comparison decides p.

This applies to a function of the semantic request and its propositional
law. It leaves room for source syntax as extra data. For arbitrary source
signatures a family of existential representatives also needs a selection
argument to give one interpretation. Classical choice suffices
noncomputably. An explicit finite enumeration permits finite selection
inside an existence proof. Executable reification instead gives images
pointwise for any signature with computable requests.

## A compilation test

For associative multiplication with a left unit, use words of generators
and opaque body applications to normalized words, with an optional trailing
unit required on the empty word. Multiply by appending letters and keeping
only the second flag. The right-unit case is dual. With both laws drop the
flag. Check evaluation preserves multiplication and reading back into the
word model returns the input before claiming unique normal forms.

Compare `((s*s)*body(s*e))*e` with `s*(s*body(s))`. Right identity and
associativity suffice. Right projection with identity body and s distinct
from e refutes the shortcut under left identity alone. On
`experiments/expressions/capability/author.forms`'s `capture`, append should
give `x x y y y x` in that order. For `Bridge.transport` use the selected
recipe term's unrestricted naturality across the raw-code evaluation map.
Replace it by the request only at the lawful endpoint. Leave the body
arbitrary so every fresh assignment is covered. Check the saved tail as in
`Lower.executes`.

`Sub.eval_substitution` preserves semantic agreement. For composition require
the second interpretation to pull lawful models back to lawful models
(`Equation.image_iff`), then use `Interpretation.eval_translate`. Recovered
composites agree semantically. Raw shape and #1046 costs remain separate.
Finite-only models can exclude F even for one generator and append.
Observation-only maps require a new separation argument.

## Evidence

Independent initial assessment from the brief and pinned sources.
I checked the selector implication with `direnv exec . lake env lean Selector.lean`
on a private scratch file using the existing imports. `#print axioms Probe.decides`
reported `propext` and `Quot.sound`. The proof above gives the construction
for reproduction. The quotient theorem and scoped test are proposals.
I ran no integrated build or audit.
