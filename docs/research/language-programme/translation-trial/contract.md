### Contract and foundations

Retain singleton templates for the pure first-order trial. One slot may occur zero or many times. Keep the whole input type, including unit and products. Splitting binary inputs and rebuilding pairs can turn an arbitrary argument `t` into `pair (fst t) (snd t)`, breaking tree identity. Expose projections as names in the reader (`Examples/TheorySource.lean:80–98` fixes two base inputs).

**Proof obligations.** For `p : P A B` use `F p : Term Q [A] B`. Substitute the translated argument via `Sub.pair Sub.terminal`. Prove translation commutes with renaming first, then simultaneous substitution, translating each component. This supplies weakening under lets. `SquareKit/FirstOrderContext.lean:83–135` handles substitution within one vocabulary. Derive tree equality for identity (`p` applied to the slot) and composition (translate each first image by the second map). Avoid extra law fields.

Evaluate each image at `((), x)`. By induction over all contexts, terms and environments, `Sub.eval_substitution` and `pull_pair` discharge the primitive case. Apply `FirstOrder.lean:119` with `Sound` and `Applications/Stack/Machine.lean:174` for every tail. This compares values. It guarantees neither equal arrows nor equal work. Test a primitive-bearing argument duplicated and discarded. Independent source equations require separate proofs.

**Separating test.** Map `f(x,y)` to `g(y,x)`, then `g(a,b)` to `shift(h(a,b))` with unary shift adding two modulo four. Change `h` from subtraction to subtraction plus two. At (0,1) results change from 3 to 1 while primitive parity agrees for every input. Removing the swap passes (0,0). Reject it against independently pinned map texts by exact image replay, even for unused symbols. Under a let, simultaneously exchange the outer inputs and verify the local stays fixed. Compare with direct tables using `Examples/FiniteTheory.lean:43–71`.

Paper assessment at `299051c3`. No builds, prior design involvement or exposure to peer reports. Proposed proofs and tests remain unchecked.
