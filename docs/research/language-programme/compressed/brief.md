# What must a compressed word consumer guarantee?

Assess [#1069](https://github.com/VladimirMarko/conaled/issues/1069)
at conaled `bb046e024be7f00189188bc67ea1de48a557d545`. The user wants
reusable mathematical libraries, checkable results and practical compilation.
The existing [addition study](../addition.md) reports a sixteen-step
word of 500045128044799860254 letters from two distinct singleton inputs,
with 114 binary calls. Direct materialization is impractical. Keep direct
list execution available for clients needing concrete output.

Consider interpreting the compiled binary stack program over measured
concatenation trees. Leaves carry payloads. Internal nodes store lengths
and an aggregate. Let-bound stack slots could reuse subtrees. Compare
an explicit arena of references, an observer interpretation without a
stored tree, and other alternatives. No representation is required.
What does the stack theorem establish about structural work and sharing?
What else must be checked? Assess construction separately from compilation,
index lookup and aggregate queries separately from enumeration, and empty,
equal and repeated payloads separately from fresh data. Consider a change
of inputs after construction. The implementation can add new modules and
standalone clients without changing the original compiler.

Inspect paths at that commit, especially `experiments/expressions/addition`,
`Applications/Stack/PrimitiveCalls.lean`, the stack and term definitions,
`Applications/Sequences/OrderedSummary.lean` and relevant index routes.
Exclude parallel work on frames and the editor. Three questions target
different potential sources of overstatement.

* **Semantics**. Which construction and query obligations follow from the
  present stack semantics? What is the smallest useful additional invariant
  or interpreter? Consider nonassociative tree shape and saved tails.
* **Cost**. How should the implementation and evaluation separate logical
  nodes, actual sharing, bit costs, indexing, preparation and serial size?
  Propose discriminating controls for small and impractically large cases.
* **Alternatives**. Compare other ways of meeting these observations,
  including alternatives outside the current abstractions. What change of
  client would change the choice? Identify reusable interfaces and boundaries.

Save independent initial reports as semantics.md, cost.md and alternatives.md
beside the brief in the private task directory. Read only pinned sources
and the issue, without looking at peer reports. Paper arguments or private
small tests in a dedicated subdirectory named by perspective are welcome.
No shared builds, checkout edits, tracker changes or further delegation.
Record limitations, references and any experiments. Distinguish what is
proved from what an implementation would need to establish.
