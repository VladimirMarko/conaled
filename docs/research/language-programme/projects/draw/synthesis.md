# State and binding in an author library

Keep the existing stack compiler. Support one new library operation
for scoped syntax. A translator can ask for a child in a larger
target context, supply expressions for fresh variables and move
the old assignments into scope. The number of new **source**
variables is independent of that change.

All three assessments of the [brief](brief.md) completed before the
pilot. They used source inspection. They share the same proposed
machine and examples, so the checks below matter more than agreement.

* [Contract](contract.md). Choose atomic failure. A successful phrase
  returns its whole word and remaining tape. Exhaustion returns
  neither. This deliberately loses any prefix before failure. On a
  one-bit tape two draws fail even though the first draw succeeded.
  The straight-line machine can run later instructions. Their result
  cannot erase a prior failure.
* [Author experience](author.md). Sequencing alone exposes the problem.
  Even with zero new source variables, evaluating the second phrase
  on the remainder from the first let needs access to a new target
  slot. The existing source induction and compiler each have useful
  interfaces. An author should supply local operation laws between
  them. A language entirely implemented in a host import would only
  test packaging.
* [Alternatives](alternatives.md). Indexed reads with a statically
  computed consumption count are promising when consumption is
  independent of data. They need a separate accounting for physical
  reads and an argument for each operation that can vary consumption.
  Revisit the static route if schedule size or independent reads
  become the bottleneck. Early termination would require different
  execution evidence.

The pilot checks open agreement by lifting a comparison from free
slots to computations. It needs stability along the chosen changes
of context. For target terms this follows from the existing renaming
theorem. A single proof handles sequencing and binding. Both bind the
first result, use a projection as the next tape and check the status
of both results. Binding also assigns a pure word projection and
discards the first word from the output. The compiler theorem then
covers arbitrary saved stacks.

On 00 the shared draw and two draws both produced 00, leaving 0
and the empty tape respectively. On 01 they produced 00 and 01.
The machine listings contained one and two draw instructions. An
unused binding still consumed one bit. Two nested bindings used two
draws and kept an outer variable available. This tests the proposed
context change and distinguishes dispatches from successful reads.
It leaves author effort, installation checks and the independent
extension for the frozen trial.
