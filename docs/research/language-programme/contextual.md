# A proof slot and the witness its author chose

Use the ordinary file when the proof is clear. On a difficult
site ask for its expected proposition and the local telescope.
Keep witness review separate. In the [relay](../../../experiments/expressions/contextual/relay.forms)
the only direct local match for **all three** goals is w. An author
who accepts that suggestion everywhere proves the theorem and loses
two of the three requested choices.

## Replay

Run `bash experiments/expressions/contextual/replay.sh` from the
repository root in the project shell. Take the printed directory as
`out`. To inspect a draft or fill a slot from the same root, use

```bash
goals() {
  lake env bash -c 'cd "$1" && shift && LEAN_PATH="$PWD:$LEAN_PATH" python3 -B goals.py "$@"' _ "$out" "$@"
}
goals relay.forms
goals relay.forms 685b6a30f0e1b67e4a30614d41b25e420e008b6a5f3399b5eea5a2c255688735 left '(along A P x y e v)' first.forms
goals expected.forms --pin expected.forms
```

The first two commands deliberately exit 2 for an open draft. A
failed check returns 1. A completed check returns 0. Supply an
independently reviewed explicit reference for real use of `--pin`.
It compares every parsed source node except entire subterms marked
with a unique ?name in that reference. This deliberately rejects
binder renaming and equivalent rewrites elsewhere. The self-comparison
above only demonstrates the syntax. In [checks.py](../../../experiments/expressions/contextual/checks.py)
changing an unprotected sibling passes, switching the protected u to
v fails, and replacing a required transport by w fails after ordinary
acceptance. The relay trial used the stricter exact bytes comparison.

[goals.py](../../../experiments/expressions/contextual/goals.py)
uses the Forms reader with extra ?name tokens in proof bodies and
accepts a site at the root, under a lambda or in an argument.
Put all use forms first for a common provider scope. Use LF, spaces and tabs. Locations are one-based character offsets
within lines. The SHA-256 ties an edit to the bytes read in that
invocation under fixed support, libraries and toolchain. The tool
writes a fresh file. It detects a changed telescope even if the
goal prints identically. Identical bytes reintroduced later are
indistinguishable. Use [history](history/README.md) for the stronger
question of which occurrence survived.

A temporary translation replaces each marked token with a failing
[tactic](../../../experiments/expressions/contextual/InspectGoal.lean).
It prints the expected type and locals, probing conversion in
isolated states. A match gives no ranking or reason to prefer it.
The checker requires the expected failures and reports for each
site and rejects other errors. Unknown targets and blocked contexts
can prevent reporting. The ordered use list names the requested
SquareKit.Author declarations. Open diagnostics depend on Lean's
elaboration and recovery. They certify neither partial solutions
nor the absence of downstream errors. A wrong-type attempted fill
reports the selected label and old position with the generated error.

A guess is a request to infer an argument. The tool defers its
display until completion. The existing [offer](../../../experiments/expressions/reuse/assist.py)
reads the installed arguments, writes the explicit source and checks
both installations against it. See [same_proof](../../../experiments/expressions/reuse/Inspect.lean)
for what follows given successful inspection of the captured entries.
A displayed expansion records Lean's choice without asserting
uniqueness across all possible proofs. The experiment trusts the
host parser, source mapping, environment capture and comparison.
Final source still goes through the ordinary Forms route.

## Matched change

After freezing the example, CLI, commands and instructions, another
session supplied the relay task. Use the second starting witness
transported across e on the left, the direct intermediate witness in
the middle, and the first starting witness transported across e on
the right. Keep the outer transports via f. Supply the first
proposition of the inner pair explicitly in the final file.

Both fresh contexts had the [earlier example](../../../experiments/expressions/contextual/example.forms),
the skeleton, provider signatures and request, ordinary checking,
the existing guess expansion and the same submission evaluator.
It ran scripts/forms.py check and compared exact bytes with the
[expected answer](../../../experiments/expressions/contextual/expected.forms).
The task required canonical spacing and preserving everything
outside the four substitutions. Both contexts reported prior
exposure to the skeleton and request through shared messages and
to similar proofs. Neither saw the other attempt. The change was
held out from tool design. It was a close adaptation for both authors.

Each request specified GPT-6.3 Astra high, twelve calls including
one initial submission and up to two repairs, stopping at first
acceptance. No time budget. Lean 4.35.0. Actual model version,
runtime configuration, token usage and cached context are unknown.
The assisted arm had an additional instruction to query first and
could fill slots directly or by command. It used three fill commands.

| Recorded work | Ordinary | With goals |
| --- | ---: | ---: |
| Supplied task files and instructions, bytes | 2,978 | 3,444 |
| Wrapper calls including submission | 1 | 5 |
| Lean invocations after setup | 1 | 9 |
| Combined command output, bytes | 1,379 | 3,581 |
| Author edits | 1 batch | 3 fills |
| Submissions / failed repairs | 1 / 0 | 1 / 0 |
| Final explicit source, bytes | 355 | 355 |

Byte counts include line endings. Inputs count the five trial
files once. Outputs count complete combined command logs, including
the same 1,379 bytes from each submission. They measure available
text. Agent prompts, earlier messages, shell commands, reports,
filesystem reads and actual model consumption are outside these
counts. The extra Lean calls were three draft probes and five
for final expansion and inspection. The incremental setup for
the probe on top of the prebuilt offer support was one Lean
module and a Python driver. Replay rebuilds support from source.

After the trial the CLI added a second source read before writing,
a digest of the written file (including any expansion) and exit 1
for argument errors. It also rejects interleaved imports. The measured logs predate those changes.

Both passed on the first submission without any failed probes.
Both wrote the transport twice, repeating the head and five
arguments. Neither needed to change an old declaration. The CLI
supplied one proposition and kept labels stable when the right
slot moved from column 48 to 42. It printed the same ten locals
six times, and the author copied three revision hashes. The
ordinary author read the proposition directly from the goal.
Lean familiarity may explain some of this ease. The witness
order was an actual author decision in both routes. No productivity
or frontend ranking follows. Try sharing the context and submitting
one batch, and measure lookup on less familiar goals in #1269.
The prescribed rejection controls in replay are independent of
the author attempts. Failed-history effects remain unmeasured.

## Open code

Each token selects one syntax site. A parameter can occur repeatedly.
A contextual metavariable can have different substitutions at its
uses. [Typed grafting](../../../SquareKit/DependentMetavariableCertificates.lean)
needs derivations of the target context and arguments, a proof of
each premise and substitution laws with stable hypotheses.
The [scoped edits](../../../SquareKit/DependentTheoryMaps/PairEdit.lean)
also require scoped paths and replacement data. A printed Lean
goal supplies neither contract. #1270 should give the translation
and the interpretation laws on a bounded fragment, including a
case where one solution is used under two substitutions.
