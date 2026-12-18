# Recursive author trial (#1462)

The baseline is conaled 814a0d18371d697429ee71d3d0e21aac4b96636c,
Lean 4.35.0, including the library and worked examples through #1461.
Use a fresh context per cell. A and B receive the same partial-loop brief.
C and D receive the same branching and guarded brief. A and C work directly
with the baseline. B and D also get Forms.lean, a candidate elaboration
of three language constructs in Lean. Freeze the protocol and interface
before choosing the held-out definitions, then freeze both briefs before
dispatch. No author sees the other submissions or participates in preparation.
This is a comparison of four agent sessions, one per cell, with no estimate
of human performance or variance. Access restrictions are by instruction.

## Common instructions

Work independently on just your assigned brief in your private folder.
Read the supplied baseline sources and briefs. Candidate authors may also
read Forms.lean. Use only those sources, ordinary Lean knowledge and the
provided ./check command. No other Lean invocation, outside search, other
agents or hints. You may use local text tools. Do not change support files.
Write your own file named for your letter, e.g. A.lean, with a namespace
matching that letter. Import Examples.JointExecution and
Examples.BranchExecution, or import Forms in the candidate arm. Use
existing definitions and general results. Prove the requested connections
to the given meanings. No postulates, proof holes, unsafe code, native
decision or changes to options. Avoid warnings. Use examples to check
the general results. Retain final work even if incomplete.

At most eight invocations of ./check per author, including probes.
Each saves the source, diagnostics and exit status. Stop on the first
complete passing submission or exhaustion. No time ranking. In notes.md
describe the obligations you supplied, messages that cost work, the
effect of the change and any assistance. Record a failed or partial
outcome honestly. Do not edit a submitted file after the last check.
No library or task changes during a run. Report any supply failure.

## Evaluation

Score each requested part by kernel checking and inspection of the actual
statement, proof dependencies and examples. An easier statement is a miss.
Keep every failed check. Record number of checks, final nonblank source
lines and which obligations remain local, separately from preparation.
A shorter file alone does not warrant adoption. Retain a form for further
trials only if it preserves the contract and removes identifiable recurring
work. Defer language adoption on unmatched capabilities or insufficient
transfer. Distinguish compiler guarantees from notation and library help.
