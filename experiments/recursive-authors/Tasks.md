# Two matched briefs

## A and B · Metered traversal

1. Define a tail loop on natural registers (remaining, charge), with a
fixed Boolean permit and natural rate. With the permit off it repeats the
same state forever, even at zero. With permission, at zero it returns
the charge. Otherwise decrement remaining and add the rate to charge.
Generalize the increment to an arbitrary function of the old remaining
count to support the change below. Prove eventual delivery iff membership
in the selected meaning for every input and answer. For permission on,
prove the exact returned charge for every input after remaining + 1 ticks
against an independent mathematical recurrence or sum. For permission off,
prove suspension with unchanged state at every budget.
2. Change the increment from constant rate to rate plus old remaining.
Interpret both programs on a second representation with an extra natural
audit register incremented on each continuing call, including disabled
calls. Erase only that register. For both versions prove that executing
the erased program in any list of cuts from the projected input gives
the projection of the instrumented run at the sum of those budgets.
Use one argument parameterized by the increment. Prove the changed answer
can differ at the same initial registers. Exercise the general results for
both increments with explicit nonzero input, including suspension.
3. A uses PartialLoop.Body and public laws. B uses Forms.Loop and Loop.move.
The same stop, return and jump logic must be executable in each arm. No
whole-loop primitive. State what prevents inferring unconditional termination.

## C and D · A coupled clock and reversed branches

1. On natural pairs use seed (2,5) and next (x,y) = (y+1,x+y).
Change the interpretation by swapping registers, with seed (5,2) and
the corresponding conjugate update. Write both updates explicitly in
coordinates. Use the guarded stream equation formed by cons of the seed
and pointwise next. Prove guardedness and agreement of the two solutions
under swap at every index. For each interpretation prove execution of
JointExecution.advance at budget n+1 and counter n delivers the
corresponding guarded solution at n. Exercise the result at index 3 with
a computed pair. Show why deleting the delay can fail guardedness using
a concrete counterexample.
2. On BranchExecution.Tree mirror the tree recursively and change any
ordered combining operation op to fun x y => op y x. Prove that executing
both postfix and dynamic programs on the mirrored input with the changed
operation delivers the original fold for every tree and operation, using
their respective published budgets. Exercise your result on an asymmetric
tree with a noncommutative operation and show mirroring alone changes its
answer. Explain why no order law for op is needed.
3. C uses existing guarded and branching interfaces directly. D uses
Forms.Clock, Clock.atTick and foldBoth. Both must connect to the existing
solve, run and value. No assumption of the required equations.
