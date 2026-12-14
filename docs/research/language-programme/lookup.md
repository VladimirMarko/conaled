# Recovering the cells of a finite model

Take subtraction modulo three. The row `d 0 2 1 1 0 2 2 1 0` gives
2 on (0,1) and 1 on (1,0). Which token determines each result?
The [reader proof](../../../Examples/AssignmentReader.lean) answers this for
every input to every declared operation in a successfully read model.

## Two directions

An [assignment](../../../Examples/FiniteAssignment.lean) chooses an ordinary
function per member of the vocabulary. Its argument type is unit, a point
or a pair of points. Both inputs and results use the existing carrier of
size `n + 1`. With distinct names, `Assignment.equiv` identifies these
assignments with tables whose names and widths match the vocabulary in order.

* `Assignment.read_encode` recovers each function at all arguments.
  Tabulation enumerates columns by the inverse of `Arity.position`.
  The nullary column is zero. The unary column is the point index.
  For pairs the column is `x * (n + 1) + y`, using Mathlib's finite product
  equivalence. This agrees with the existing evaluator.
* `Assignment.encode_read` recovers every original row and cell in order.
  Every column has an argument, so there is no unobserved padding.
  Without unique names the first row can shadow a different second row.
  A short row can still return zero through sparse lookup. Re-encoding
  fills the missing cell and changes that row.

## Reading a file

Start `readOps` with the empty vocabulary. On success `read_unique`
gives distinct names. A successful `readModel` supplies the row shapes
and bounded values. Together they imply `read_roundtrip` when run in
sequence. With distinct names, `read_cell` locates the original number
token in the named row. Only the prefix consumed by the declared
operations contributes. Its zero-based index after the name is the evaluator’s
column. The parser can leave a suffix for its caller.

These guarantees concern tokenized rows and the resulting values.
They do not recover the spelling of a number from its value, validate
the caller's remaining input or identify which table the author meant.
The [four-cycle](tables.md) illustrates the last limitation.

## Replay

Run `lake build Examples.AssignmentControls` in the development environment.
The [examples](../../../Examples/AssignmentControls.lean) check both reader
stages, a trailing row with a repeated name, three arities, duplicate
declarations, missing rows and cells, order and range.
