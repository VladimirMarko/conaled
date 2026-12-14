### Author assessment

Run the bounded trial. One typed input slot per image lets authors specify operand order, sharing and omission while the library handles weakening under lets. `FirstOrder.lean` supplies products and projections. `SquareKit/FirstOrderContext.lean` supplies `Sub.lift_pair` and `Sub.eval_substitution` within one vocabulary. Prove compatibility across vocabularies once.

**The existing reader exposes the wrong inputs.** `Examples/TheorySource.lean` lines 66–98 always start programs with two base names. Reusing that entry point could let a nullary image read a caller variable. Expose the context-parametric body reader and start each image afresh with zero names, one name or two projections of one product variable, following `Examples/FiniteTheory.lean` lines 15–18. Reject missing or duplicate rows, wrong arities and references to a previous image’s local. Distinguish variables from nullary calls explicitly where names collide. Rebuilding a pair of projections changes the syntax of a product variable. Allow forwarding the whole slot if files must express syntactic identity.

**Try two maps.** Send `f(x,v)` to `mix(v,x)`, then `mix(a,b)` to `let t = a in pick(t,b)`. Left selection gives 1 on (0,1). Replacing only the target table with right selection gives 0. Dropping the swap passes (0,0). Following `Examples/TheoryReplay.lean`’s request pattern, independently read the supplied texts and request, check each image and the exact translated tree against replay, then verify stack results. Reject stale evidence while accepting intentional edits with fresh claims.

Compare with directly writing the target program. Change the source under a let, retarget the table and prove parity preservation for left versus right selection **only for same-parity operands**. Record edits, failed obligations, parser and proof setup, and primitive calls for duplicated and ignored arguments separately.

Inspected revision `299051c3` and the supplied brief and issue. Paper examples only. No build, author measurements or exposure to other assessments.
