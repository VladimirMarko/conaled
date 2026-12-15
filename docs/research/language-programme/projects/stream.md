# A parser that hands back its next decision

Give the parser a budget of two letters and two chunks, each
containing one zero. It reports

```text
prefix right factors [] last 1, remaining 1
resume left factors [1] last 1
```

The first answer uses the right alternative. Its only zero is the
final token. After the second zero the parser switches to the left.
The repetition now contributes one token of length one. Both
answers are positive. A recognizer alone would miss the change.

## Run it

From the project root in the development shell, the ordinary
command needs no author translation.

```sh
d=experiments/expressions/stream
base=$(mktemp -d)/base
bash "$d/manual.sh" "$base"
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"
  lean -j1 -EhasSorry --run "$1/Direct.lean" 2 0 0' _ "$base"
```

Keep the two shell variables to try the author project.

```sh
lake build Examples.ExpressionLibrary
cp "$d/Adapter.lean" "$base"
lake env bash -ec 'export LEAN_PATH="$1:$LEAN_PATH"
  (cd "$1" && lean -j1 -EhasSorry -o Adapter.olean Adapter.lean)
  python3 scripts/forms-project.py run "$2/Stream.forms" stream 2 0 0' _ "$base" "$d"
```

Try `2 0 1` for a rejected second chunk, `1 0 0` for exhaustion,
or `0 - -` for two successful empty queries at zero budget.
Run `bash experiments/expressions/stream/replay.sh` for both
implementations, their installed proofs and three negative controls.

## What the author defined

[Pattern.forms](../../../../experiments/expressions/stream/Pattern.forms)
defines a token accepting either the empty string or a single zero.
It binds the token locally and uses it twice, in a repetition
and once more after that repetition. The host supplies an outer
alternative between identical copies. [Policy.forms](../../../../experiments/expressions/stream/Policy.forms)
starts on the left and flips the outer choice at each letter.
[Stream.forms](../../../../experiments/expressions/stream/Stream.forms)
combines the two, specifies a reference that reads from the start
and proves agreement by applying the [adapter](../../../../experiments/expressions/stream/Adapter.lean).
The inner split order and treatment of empty factors come from
the existing proof parser.

A repeated empty token matters. On empty input the default choice
has no factors. [Another legal parse](../../../../experiments/expressions/stream/Cases.lean)
has one factor of length zero. The [record proof](../../../../experiments/expressions/stream/Recover.lean)
shows that for this grammar at a fixed word the tag, list of
factor lengths and final length determine the exact decision.
Here a token's length determines its entire parse. This argument
would fail for a token with two indistinguishable alternatives.

## What crosses the interface

The [design comparison](stream/synthesis.md) starts from an indexed
machine with observations and transitions. At a given budget its
behavior has a unique representation as a witness trie. After
following the children for the prefix, return the function that
answers every suffix query within the remaining budget. Exact
answer families also determine tries. This lets a small entry
carry a dependent result without changing the project interface.

[The service](../../../../experiments/expressions/stream/Service.lean)
pairs the request with its optional residual. A request that
exhausts the budget before the prefix ends has no residual.
Otherwise the caller can supply any fitting suffix, including the
empty one, and receive a decision. A suffix beyond the remaining
budget gives exhaustion. The [consumer](../../../../experiments/expressions/stream/Consumer.lean)
uses the residual twice in the same process. The CLI reads both
chunks at startup. No continuation is serialized between commands.

## Three ways to make a mistake

An early version put the state in the wrong argument of the bit
eliminator. Both the program and its specification used that same
wrong transition. The generic proof passed. The prefix chose left
and the resumed answer also chose left. The [independent theorem](../../../../experiments/expressions/stream/Installed.lean)
compares the installed policy with negation and rejects this version.

Conversely, redirecting the transition to a wrapper or redirecting
the local token to an alias passes the theorem. The [selection check](../../../../experiments/expressions/stream/Select.lean)
compares three installed definition bodies with independently
elaborated expressions for execution, local binding and the two uses.
It rejects both redirects. This complements the five entry references
checked by the [project inspector](entries.md). The comparisons cover
specific expressions in the imported environment. They leave
transitive definitions and executable overrides outside the check.

## Replacing an open definition

For a fixed grammar index and depth, [agreement](../../../../experiments/expressions/stream/Open.lean)
means equality of every fitting decision under every assignment of
tries to open leaves. Trie extensionality turns this into equality
of the values used by the indexed fold. Substitution therefore
preserves agreement even when the context uses a leaf twice.
[The binding law](../../../../experiments/expressions/stream/Scope.lean)
lifts subsequent substitutions past a fresh variable and shows
that they commute with instantiating the local definition.
[The installed instance](../../../../experiments/expressions/stream/Replace.lean)
applies the replacement and a further substitution to the actual
repeated uses, starting at any memory state with the same policy.

Changing the policy is a different operation. For a fixed inner
trie, [the policy test](../../../../experiments/expressions/stream/PolicyTest.lean)
allows different memory types and transition functions. It proves
equality of the two resulting tries exactly when their tags agree
on every accepted word up to the given depth. The test includes
any successful prefix at which a caller can stop. It cannot justify
a change to the split order or a context that reads hidden state.

## Reading the baseline costs

The common preparation covers 548 lines and 20,387 UTF-8 bytes
in the fourteen modules from Answer through Consumer in the
[ordinary build](../../../../experiments/expressions/stream/manual.sh).
This includes the reference grammar, parser, choice policy, execution
proof, tests, input parser and display. In particular, the two-line
Direct module only launches an existing client. Counting those two
lines as the cost of writing the ordinary parser would omit the
mathematics and most of the implementation.

The author path adds 38 lines and 1,659 bytes for the adapter,
51 lines and 2,622 bytes for the three author files, and six lines
and 158 bytes for the five references and entry name. Installed,
Select and Replace add another 71 lines and 2,722 bytes of
independent checks. These are file sizes from `wc -lc`, including
imports, comments and whitespace. They omit previously available
libraries, scripts and generated text. The paired extension uses
the prepared implementations to compare the work of a new policy.

## What a caller cannot test

After the baseline freeze, the [independent request](../../../../experiments/expressions/stream/challenge/setter/request.md)
required a pulse on the first zero in each group of three. A
one resets the count. The two words in a command are chunks of
one input. The [reference](../../../../experiments/expressions/stream/challenge/setter/Reference.lean)
counts trailing zeroes directly and reduces modulo three. Its
agreement theorem accepts a relation between an implementation's
memory and that count, with obligations for initialization, each
bit and reading the tag.

Seeing a single pulse at length one could suggest that later
pulses are unnecessary. That mistake passes the visible example.
After two zeroes followed by two more, the fourth zero must select
right. A policy pulsing only once selects left. Recognition agrees
on every word. More generally, every deterministic tag policy
meeting this specification needs at least three reachable states.
The empty history and two zeroes both select left, but appending
a zero distinguishes them. One zero already selects right.
This argument fixes the inner parser and the interface through
which the tag depends on memory.

There is also a stronger limitation. Every accepted word in this
grammar contains only zeroes. Each token is empty or one zero,
and repetition and concatenation preserve absence of ones.
[The invisibility proof](../../../../experiments/expressions/stream/challenge/Invisible.lean)
shows that ignoring a one instead of resetting the count gives
the exact same decision on every word. Even a caller allowed to
choose any budget, prefix and subsequent suffix cannot observe
this mistake through the specified result. The reset requirement
has independent content only when the transition is exposed or
the policy is used with another grammar.

## Independent extension

The two clients, protocol and tools were frozen on
[56403bbb](https://github.com/VladimirMarko/conaled/commit/56403bbbdd1ae95f480c8f0abd7007fd2bb07c02)
with the [additional files](../../../../experiments/expressions/stream/frozen.sha256)
recorded here. An independent [setter](../../../../experiments/expressions/stream/challenge/setter/setter.md)
provided the reference and examples. Only the request was shared.
The [Lean author](../../../../experiments/expressions/stream/challenge/ordinary/ordinary.md)
and the [project author](../../../../experiments/expressions/stream/challenge/forms/forms.md)
used fresh contexts, separate copies of the appropriate files,
compiled support, documentation and local tools on one machine.
They were instructed to work independently. The requested model
configuration for the three participants was gpt-6.3-astra at high
effort. Exact deployment revision is unknown. No time or token
limit was set for the trial. The submitted reports use original
workspace paths. The replay below reconstructs the work separately.

One author used a three-element state. The other used natural numbers
with a modulo update and checked equations on the three reachable
states. The [independent comparison](../../../../experiments/expressions/stream/challenge/Agreement.lean)
relates both to the reference at every step, including on ones,
then proves equality of the installed residuals for every request.
This checks what the authors meant by a pulse separately from their
proofs that execution implements their chosen transition.

Both authors reused the existing binding laws and proved agreement
on open replacements. The ordinary proof also allows two different
pointwise agreeing substitutions. The project checks a family of
replacements and instantiates it with another binding at every
depth. Its [proof](../../../../experiments/expressions/stream/challenge/forms/PulseReplace.forms)
is written in the author language. The [selection test](../../../../experiments/expressions/stream/challenge/InspectPulse.lean)
checks execution and the ordinary entry constructor, including its
anonymous specification field, and the ordinary local definition
and both uses. The project reuses the baseline Pattern module
checked earlier and a new five-reference selection. The same
limits on transitive evidence apply.

The ordinary files contain 80 lines and 2,791 bytes. The four
project sources contain 156 lines and 7,805 bytes including the
replacement and observation tests. Both totals exclude reports
and selection files. The authors reported roughly three and six
minutes respectively, including verification. There were no
reported proof failures on either route. The obligations and
coverage differ. These timings give no general productivity
estimate.

Keep the observation and transition interface for clients such
as this one. It lets the policy act on a live residual, while the
open fold handles grammar construction and substitution. Neither
representation needs to displace the other. The dependent
continuation fits the existing entry type. The trial leaves
serialization and unbounded execution open.

```sh
d=experiments/expressions/stream
log=$(mktemp)
bash "$d/replay.sh" | tee "$log"
bash "$d/challenge/replay.sh" "$(sed -n '1s/^Evidence in //p' "$log")"
```
