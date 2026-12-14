# Finite author trial

Keep the expression format for experiments with supplied operations. Prefer
Lean for routine authorship for now. The strongest result is that the author
can **define** a shared transformation, pass it to a general proof and prove
equality of two presentations of a function, with no extension to the
translator or host library. This tests composition within an existing model
interface. It leaves creation of new model data and primitive maps open.

## Prediction and checks

In Examples/PathControls.lean, addTwo sends start to **one** step from
start and keeps step. The name reflects the table action. In new.forms,
`twice = after shift shift` therefore gives two steps, and the unchanged
identity and shift prefixes give two and three respectively. I predicted
that swap would change from (2,0) to (0,2), fixed would stay at (0,0),
and parity agreement and separation on swap would survive. The shared
staging theorem should still apply with the new suffix.

The baseline checked. Changing only the suffix in stale.forms gave three
type errors at staged, first and second. In new.forms I replaced shift
in the staged conclusion and proof with twice, reversed low and high in
the two exact statements and witnesses, and retained separated and accepts
unchanged. Replay passed. The exact results concern swap at initial with
both inputs low. On fixed the formal claim checks parity agreement only.
The additional syntax theorem checks the translated initial program itself,
distinguishing two steps from zero even though swap cannot. Staging holds
for every prefix and program via stages, which wraps translate_compose
in SquareKit/FirstOrderInterpretation.lean.

I wrote follow using all and fn and retained the parameter version as short.
Equivalent proves equality at Arrow → Arrow by same and definitional
conversion. No function extensionality proof or sampling was needed.
The three unused binder warnings come from naming the input of a constant
codomain in all. The grammar offers no anonymous binder. Errors locate
generated Lean lines, which I could trace using the emitted source comments.

## Costs and limits

The matching Direct.lean uses the same prepared library. It took one repair
because Lean reserves prefix. Renaming it pre fixed all errors. Generated
names avoided that collision. The forms file passed on the first repair
after the deliberate negative test. It lists 24 imports and repeats types
and propositions for same and pair where Lean uses rfl and conjunction
notation. I counted 1,469 bytes versus 1,058 for Lean excluding #print lines,
including setup in both. Forms automatically prints declarations and axiom
reports. These sizes describe these particular renderings only.

Both rely on Lean elaboration, including implicit indices in Arrow,
definitional reduction and decidability inference for the lone compute
(by decide +kernel). All seven theorem pairs report propext, with Quot.sound
also for staging. Replay checks the translation against emitted bytes and
checks Lean. It gives no independent proof of translation correctness.
The prepared Examples/ExpressionLibrary.lean supplies the models, primitive
maps and composition law. No new host support was written.

Next ask an author to construct a third table with a four-cycle and check
two versus three steps there. First expose ordinary table constructors
through the library, with no new syntax or completed example. Compare
setup, edits and diagnostics against Lean. That separates the cost of the
fixed exports from the cost of expressing the new model.

## Reproduction

I saw the brief, supplied finite client and library, translator, path controls
and prior shared-path account before testing. No peer reports or coaching.
Inputs matched f9bb8b67. Lean 4.35.0, existing build, single Lean job,
unchanged budgets. Model effort and resource allocation unrecorded.
This was a single assisted-by-example trial, with the Lean control written
second. No full audit, build or timing comparison.

Run in the project shell from the root with work set to this directory.
The stale and Reserved checks are expected to fail. The corresponding
logs are base, stale, new, reserved and direct with extension .log.

```sh
python3 scripts/forms.py check experiments/expressions/finite.forms
python3 scripts/forms.py check "$work/stale.forms"
python3 scripts/forms.py emit "$work/new.forms" > "$work/New.lean"
python3 scripts/forms.py replay "$work/new.forms" "$work/New.lean"
lake env lean -EhasSorry -j1 --stdin < "$work/Reserved.lean"
lake env lean -EhasSorry -j1 --stdin < "$work/Direct.lean"
```
