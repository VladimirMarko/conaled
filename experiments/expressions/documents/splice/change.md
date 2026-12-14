# Splicing independently edited versions

Add one binary source constructor `splice p q`. Give each child **the
same incoming document at the splice**. Publish the heading from the
result of p and the body from the result of q. Each child can be any
edit, including another splice. There is no concurrency requirement.

Use this exact tree as `newTrial`, where H denotes heading, B body,
and copy names its source. Sequence runs left to right.

```text
splice (seq (copy H) (add H 1)) (seq (copy B) (add B 0))
```

Use the existing names and types for the extended language and
pipeline. In Lean add `Edit.splice : Edit → Edit → Edit`. In the
expression route add `splice : Edit → Edit → Edit` with a sixth
independently supplied binary operation after scope. Preserve all
five former operations and their positions. Extend the evidence for
the whole language to six constructors. Allow arbitrary nesting with
the old operations. The constructor must remain visible when the
program is interpreted as syntax.

## Required declarations

The following signatures use mathematical notation. Write them in
your own route, in the original namespace. Use the existing spelling
of operations, pairs, projections and equality. In expressions use
Doc for Document and direct for run. All displayed arguments are
explicit in the written order. All words are finite lists of bits,
including the empty word.

```text
newTrial : Edit
spliceRule (p q : Edit) (d : Document) :
  run (splice p q) d = ((run p d).1, (run q d).2)
newResult (d : Document) :
  run newTrial d = (d.1 ++ [1], d.2 ++ [0])
```

On the expression route also supply `newBuilt : Generated newTrial`.
Preserve the general proofs, including the intermediate simulation
and the stack theorem. In Lean these include `simulate`, `correct`
and `end_to_end`. In expressions these include `simulation`, `correct`
and `verified`. Their existing signatures must apply to the extended
language with the existing quantifiers over inputs, starting states
and arbitrary typed tails. Keep the original example and evidence.

Give `newRun` as the actual stack execution of the compiled newTrial
on the document `([1,0],[1,0])` with a single extra word `[0,1,1]`
on the stack. Its type is `Document × (Word × Unit)` in Lean or
`Output singleTail` in expressions. Supply

```text
newChecked : newRun = (([1,0,1],[1,0,0]),([0,1,1],()))
```

Use the common brief's submission and reporting rules. Describe any
client migrations, including old external inductions and claims
about which row pairs are expressible. The independent comparison,
controls and realization clients remain outside your submission.
