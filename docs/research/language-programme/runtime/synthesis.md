# Which executable should stand for the scoped program?

Read the [brief](brief.md), [contract](contract.md),
[toolchain](toolchain.md) and [client](client.md) assessments.
All three assessors completed independent reports before synthesis.
They shared the repository, pinned issue context, configuration request
and host. The individual reports describe their tests and exposure.
Their examples are initial assessments of the proposal.

**Keep a small binary. Feed it the actual emitted instructions.**
The contract and client arguments justify an even smaller calculation
for the pair alone. A function that appends the two words in the right
order and returns its supplier argument could pass every pure test
while discarding the compiler output. The compiler is an intended
consumer here. A private pilot during assessment found a stronger
route. Erase types from each of the existing stack instructions and
prove a simulation for the entire single-operation instruction set.
Then check that the 42 instructions in the executable module are
definitionally equal to the list emitted from the translated example.
This retains the compiled sequence without linking the proof library.
It changes the interpreter, data representation and failure handling.
Use the ordinary runner separately for its own listing and outputs.
No cost or binary identity claim transfers between the two.

## What the proof can discharge

The client and contract reports both use the projection argument
from the supplier example. Once a successful execution preserves
the tail, the remaining pure obligation is exactly preservation
of the requested word by the supplier. A direct proof about the
chosen implementation suffices here. Equality with an intended
supplier is useful only with that supplier's independent specification.
Include the input word in the comparison even if the program result
is the same. Keep all three arguments open. Check the printed
observations separately with literal arguments, including a changed
first word, a non-palindromic saved word and malformed calls.

The strongest objection to checking only the top replacement is
the contract assessor's nested reversal. Its two open equations
hold in the kernel. The selected helper runs another implementation.
The toolchain assessor went further. A local compiler simplification
can leave the imported attributes and the logical body apparently
unchanged. Even the whole exported replacement map can then miss
a changed execution. An inline external can lack an external symbol.
Checking all the names recovered from a logical definition does
not close either gap.

## What to test before accepting a build

1. Pin the source program and prove the instruction equality and
   simulation on the same generated project. Reject a changed
   program. Preserve the original client and ordinary command.
2. Restrict the supplier to reviewed source templates and a fixed
   import environment. Compare rejection of every local override
   with admitting a specified one backed by a checked equation.
   Check the actual selected names, supporting helpers and external
   entries. Refuse unknown templates, including local changes that a
   later environment inspection cannot distinguish. This deliberately
   sacrifices generality. Compiler rewrites in the fixed library
   remain trusted.
3. Record generated code, build inputs, executable identity and
   exact invocations. Compare bytes on both streams and status.
   The contract assessor's extra diagnostic demonstrates why
   value equality cannot establish even this narrow process claim.
   Measure the checking and execution work independently.
4. Leave arbitrary module admission, effect and resource contracts,
   complete build provenance and equivalence of the linked machine
   code to the logical program open. The scoped experiment can test
   conditional policies and observe real invocations without solving
   these stronger problems.
