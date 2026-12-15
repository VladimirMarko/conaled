# A pulse in the parser

Add a second runnable entry named `pulse`. A pulse marks the first
zero of each successive group of three zeroes. Start with a count of
zero. On `0` advance the count by one modulo three. On `1` reset
it to zero. Choose the right copy exactly at count one and the left
copy otherwise. The count describes the behavior. Choose your own
representation.

Count each consumed bit once, including across the chunk boundary.
Reading a decision, entering a local binding, taking a new star
factor or crossing the final split leaves the count alone. A new
request starts afresh. Implement the update on both bits even when
the grammar would reject.

Keep the original grammar and repeated local binding. The two
alternatives still share the same inner parser. Preserve its exact
selected witness, including split, ordered factors and empty factors
if present. Keep the original reader, display, budget convention and
result type. The result must let a caller ask about *any* suffix within
the remaining budget. A rejected prefix still has a residual if it
fits. Exhaustion and rejection stay distinct.

## Deliverables

Leave the baseline unchanged. Add named declarations `start`,
`move`, `choose` for the policy and `run`, `expected`, `law`
for the entry, using fresh modules or namespaces. Use your route's
usual entry mechanism. Keep the compiled parser in the execution path.
Prove for every request that the entire result equals the baseline's
from-start specification instantiated with your new policy, including
all legal continuations. Explain why your chosen transitions realize
the stated count and how forgetting the witness gives recognition.

Identify the exact installed declarations selecting the policy,
transition, entry and repeated local binding. Explain what replacing
the bound parser preserves, which hypotheses ensure this under both
orders of nested substitution, and how the outer policy interacts
with the replacement. Cite the applicable checked laws and identify
any gap. Follow the accompanying trial protocol for the work log,
proof and tool boundaries.

## Run

Use the provided shell and support modules. Run with budget, prefix
and suffix as the three arguments. Each chunk is a bit string, with
`-` for an empty chunk. From the repository root in the development
shell, set `D` to your absolute workspace path with the support
oleans. Use only the command for your assigned route.

* Direct Lean should supply `Pulse.lean` with `Pulse.entry` and a
  runnable main. Run
  `lake env bash -c 'cd "$1" && LEAN_PATH="$PWD:$LEAN_PATH" lean -j1 -EhasSorry --run Pulse.lean 3 0 00' _ "$D"`.
* An author project should supply `Pulse.forms` with entry `pulse`.
  Run
  `LEAN_PATH="$D${LEAN_PATH:+:$LEAN_PATH}" python3 scripts/forms-project.py run "$D/Pulse.forms" pulse 3 0 00`.

For this example the two output lines should read

```text
prefix right factors [] last 1, remaining 2
resume left factors [1, 1] last 1
```
