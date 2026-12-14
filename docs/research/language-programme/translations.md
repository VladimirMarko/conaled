# Interpret an operation by a program

[Issue #941](https://github.com/VladimirMarko/conaled/issues/941)
tries two ways of running an authored interpretation. Translate when
the actual target tree matters. Compile the source directly with an
implementation of each operation when it is important to evaluate each
argument once on the stack. Both are library constructions over the
existing pure first-order compiler.

To compare two routes on every open program, see
[comparing compiled interpretations](comparison.md).

## Replay

Use the project environment from the root. For the
[example file](../../../experiments/interpretations/turn.maps), run

```bash
lake build Examples.InterpretedOperations Examples.InterpretationReplay
file=experiments/interpretations/turn.maps
interpret() { lake env lean --run scripts/Interpret.lean "$file" "$@"; }
interpret run move basic 0 1
interpret run move changed 0 1
out=$(mktemp -d)
interpret emit move basic 0 1 > "$out/Replay.lean"
cat "$out/Replay.lean"
lake env lean -EhasSorry "$out/Replay.lean"
lake env lean -EhasSorry experiments/interpretations/Turn.lean
python3 scripts/test-interpret.py
```

The results are 3 and 1. In the printed tree `#0` is the newest
variable. Before any binding it is `v`, with `x` at `#1`. An operation
call starts with `@`. For example, `@shift(#0)` uses the value just
computed by `diff`. The full tree retains projections of constructed
pairs, which makes even this small example hard to read.

The [reader](../../../Examples/InterpretationFile.lean) accepts one
program, two lists of images and two target models. This is enough to
test composition and a change of model. Start with `op NAME ARITY` rows
and `program NAME` followed by lets and a return. After `middle` declare
its vocabulary. Supply one `image NAME PARAMETERS` and body for each
source operation in declaration order. Repeat after `target` for each
middle operation. Finish with the carrier size and two model tables,
using the [finite reader](theory-files.md) conventions.

Each image has its own environment. Arity zero introduces no parameters.
A unary operation names its argument. A binary operation names the two
projections of its argument. Formal names must be distinct. In a body a
bare name resolves to the nearest local when present and otherwise can
call a nullary operation. Use fresh names to avoid hiding constants.
The file syntax exposes no whole-product variable or forwarding form.
Library identity can use the whole argument directly.

## What the author changes

* The first image sends `turn a b` to `mix b a`. The second sends
  `mix a b` to a let computing `diff a b`, then `shift` of that result.
  In the basic model these are subtraction modulo four and addition of
  two modulo four. The start constant maps through seed to zero.
* Exchanging `x` and `v` in the source let changes the basic result
  from 3 to 1 at (0,1). Exchanging `a` and `b` in the first image also
  changes that result but retains 2 at (0,0). Changing just the
  sixteen-entry subtraction table adds two modulo four. Neither edit
  requires changing the compiler or binder rules.
* The [direct control](../../../experiments/interpretations/Turn.lean)
  writes the final program with two lets, including the unused zero.
  It agrees with the translation for every pair of inputs and every
  target table on this four-element carrier. For this one request
  writing the target directly costs less than constructing two maps.
  A map applies to every program in its source vocabulary.

The control checks the complete job against a separate typed description
including both image functions and all tables. It proves preservation of
parity for arbitrary target programs on parity-related inputs. This
cross-model result needs primitive compatibility proofs. It does not
make the two target interpretations equal. In the induced source models
`turn (turn x v) v = x` holds in both. The equation
`turn start start = start` holds in the changed model and fails in
the basic one, even though the two sides there have equal parity.
The map syntax imposes neither equation.

## What the compiler checks

[Interpretation](../../../SquareKit/FirstOrderInterpretation.lean)
assigns a primitive from A to B a target term of type B with one free
slot of type A. Substitution of the translated argument implements
application. Renaming commutes with this substitution. Lifting a
simultaneous substitution through a let then gives
`translate_subst`. Identity and composition hold on syntax trees,
and the maps satisfy the unit and associative laws. No builder has
to supply these proofs.

Evaluating an image at its argument defines the pulled-back
interpretation. `eval_translate` works at any environment and carrier.
The second compilation route implements each source primitive by
pairing the terminal map and identity to supply the singleton environment,
then running the compiled image. `agree` compares denotations for any
sound target. It does not equate target arrows. The
[stack theorem](../../../Applications/Stack/Interpretation.lean)
preserves any preexisting stack tail through either route.

The [raw examples](../../../Examples/InterpretedOperations.lean)
exchange two arguments under a local binding. At (4,1) this changes
the answer from 0 to 2. They also show why product reconstruction
and argument use matter. Rebuilding a pair of projections from a
variable changes the tree while preserving its value. An image that
uses the result of a primitive twice takes three primitive calls inline
and two via direct compilation. Ignoring that argument and returning
a target constant takes one inline and two directly. These counts
come from the actual compiled blocks. The named syntax already requires
a let for nested calls. There is no claim about elapsed execution time,
effects or termination outside this total language.

## Replay and trust

The [command](../../../scripts/Interpret.lean) prints a suggestion
with an absolute file path. Check that path, request, display and
answer against the intended inputs before relying on a replay.
[Verification](../../../Examples/InterpretationReplay.lean) checks
literal token rows against the file, then resolves the selected program,
model and inputs. It relates the actual typed translation to successive
translations by tree equality and proves stack agreement with the
pulled-back model for every input. The rendered string is checked in
the forward direction. No inverse of the printer is assumed. Equal
token streams can survive whitespace edits. Changing a token, even
in an unused image, invalidates the old row evidence.

The [tests](../../../scripts/test-interpret.py) reject omitted and
misordered images, wrong arities, duplicate parameters, references to
the caller or a previous image, invalid requests, an altered binder
in the display and stale evidence after the sample-preserving edit.
Fresh evidence for the edited map passes. Lean supplies binding
in the metalanguage, elaboration, the kernel, proof scripts and module
imports. The reader, maps and representations of source binding are
definitions. The generator and its diagnostics alone prove nothing.

The general translation and stack interface took 145 and 27 lines,
the reader and replay about 170 more, besides the command, examples and
existing syntax, substitution, finite models and stack proofs. The typed
control duplicates the maps, tokens and models for an independent check.
On Lean 4.35.0 with built imports the generated replay for (0,1) took
1,298 bytes including a machine-dependent path. One run recorded 6.68 s
of type checking for it and 6.77 s for the independent control, including
kernel work. These counters omit imports. Use [checked token reuse](reuse.md)
when checking multiple claims. This was an implementer trial. Independent
author effort and wider usability remain unknown.

## Design challenge and decision

Three reviewers considered the [same brief](translation-trial/brief.md)
independently. The [contract assessment](translation-trial/contract.md)
identified the product identity problem. The [author assessment](translation-trial/author.md)
identified accidental caller inputs and name collisions. The
[alternatives assessment](translation-trial/alternatives.md) suggested
compiling images directly as a control. All three were paper assessments.
The checked cases above support keeping one typed slot, a fresh image
environment and both execution routes. The file reader retains the
existing local-first rule for bare names. A dedicated constant spelling
and forwarding a product intact remain possible authoring experiments.

The [dependent template construction](../../../SquareKit/DependentTemplateExtension.lean)
handles operations on a different expression grammar with its own binding
structure. This trial stays with the typed first-order compiler so the
existing substitution and stack results apply directly. It supplies no
general translation of dependent judgments. The [equation trial](equations.md)
checks declared laws in a model and carries a proof through both maps.
