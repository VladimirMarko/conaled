# What storage does a fused finite consumer save?

For [#774](https://github.com/VladimirMarko/conaled/issues/774), take a
finite list, a total pure map, a Boolean test on mapped values and a
left fold. [The source law](../../SquareKit/ProducerFusion.lean) starts
from ordinary list map and filter. Appending one retained item to an
ordered prefix becomes one consumer step, and rejection leaves the state
unchanged. This is the commuting equation for
[reachable fold fusion](../../SquareKit/ListFusion.lean). Choosing list
append as the consumer observes every value, including order and duplicates.

## Execution model

The caller keeps n input cells and one accumulator slot throughout, including
the result. All are present on entry. Each new intermediate list cell
counts once when reserved. A call counts one scalar invocation of the map,
test or consumer. The model excludes payloads inside slots, host stacks,
temporary registers, instrumentation, release work and the internals of
scalar functions. In particular the list-valued observer tests semantics.
Its internal append allocations are outside the storage theorem.

* The stored evaluator builds a fresh mapped buffer. It holds all of it
  while building a fresh filtered buffer of length k. It releases the mapped
  buffer before consumption and releases the filtered buffer on return.
  The collector counts each actual successful write and updates peak at
  that point. Its exact execution lemma requires the incoming peak to cover
  incoming live cells. Both releases have enough cells by those write counts.
* The direct evaluator maps and tests one item, conditionally updates the
  accumulator and continues on the tail. It makes no intermediate list.
  Only an accepted item triggers the third scalar call.

| Observation | Stored | Direct |
|---|---:|---:|
| Newly allocated cells | n+k | 0 |
| Peak live cells | n+1+n+k | n+1 |
| Live on return | n+1 | n+1 |
| Scalar calls | 2n+k | 2n+k |

Peak excess equals cumulative allocation here because both buffers coexist.
A storage-reusing filter or earlier release can change that equality.
These numbers do not estimate bytes, runtime or optimal space.

## What crosses compilation?

[The digit client](../../Examples/ProducerFusion.lean) increments, selects
even values and accumulates decimal places. Input [1,3,1,2,5] yields
[2,4,2,6] and 2426. A sum alone misses reversal. The author gives the
same map, test, step and seed to either evaluator. Using the existing
[fold compiler](../../SquareKit/ListFoldCompiler.lean) also requires a
typed seed and body and an interpretation of their primitives. Here
the author supplies increment and a conditional digit update alongside
zero. The target must implement this conditional operation. Every sound
target then recovers the stored result. Realizing the direct branch and
its storage schedule on a backend requires separate evidence. This trial
does not justify a new frontend constructor.

The shared-counter control increments on mapping and tests the parity of
the current count. Mapping twice before testing retains both items. Testing
after each increment retains only the second. Moving those operations
would require an effect law. The [original assessment](graded-ownership-and-fusion.md)
also discusses divergence, which lies outside finite total execution.
