# Changing a parser's memory

The same grammar can give many answers on one word. Here the
inner parser chooses the split and the exact factors. A second
machine chooses between two copies of that parser. Its state can
change at every letter. Reading a decision leaves that state intact.

## Setting a new policy

After the two baselines and tools are frozen, supply a deterministic
initial state, update on each bit and outer tag selection. Require
genuine memory observable on accepted words. Keep the inner parser,
budget convention, grammar, output type and repeated binding fixed.
Check feasibility against both sets of available library operations.
Choose a rule that can be stated independently of its implementation.

Write a public request with a visible example, requested declaration
names and execution instructions. Give the coordinator a separate
reference description in Lean for all inputs, an incorrect policy,
a hidden separating input and checked results. Include an observation
that needs the residual for a second chunk. Explain why recognition
alone cannot distinguish the policies, and which accepted words
require distinct memory states. Freeze all materials before releasing
only the public request.

## Independent implementations

Each author gets one baseline, its dependencies and the same public
request in a fresh context. Use the existing tools and library.
Avoid the other route, the setter's private materials and other agents.
The workspaces share a filesystem. Separation relies on following
these instructions.

Supply a runnable entry with a proof for arbitrary inputs. State how
its policy acts on the grammar under repeated and nested replacement.
Show where each condition on the replacement is used. Preserve the
previous entry. Identify the exact declarations meant to select the
transition and local binding. Include commands to reproduce the
result, a log of attempts and assistance, prior exposure, elapsed
time and the changes needed in the host language. Record obstacles
precisely if part of the task is inaccessible.

## Evaluation

Preserve the original submissions. Keep coordinator changes separate.
Replay both paths, including the direct one without the author tool.
Check the installed definitions, then independently compare the
selected parses with the reference, including the hidden control.
Check exhaustion separately from rejection. Test a redirect with
equal behavior. Report how the two presentations localized the
change and which parts required Lean. A single comparison can expose
a limitation without estimating typical author effort.

## Conditions shared by the two routes

Use only the supplied files, the ordinary repository documentation,
the frozen dependency sources and the development shell. The Lean
route may add direct Lean code. On the project route, put new
definitions and proofs in author files. A separate Lean check may
test them or demonstrate a gap. Identify such a check explicitly.
Do not put a solution in a new host library and import it as if it
were already available. Keep the baseline files unchanged in both
cases. Additional source files must coexist with their respective
baselines. There is no time or token cutoff set by the trial.
Report significant failed attempts and the reason for choosing
each repair. Do not wait for instructions about routine choices.
