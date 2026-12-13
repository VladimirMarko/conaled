# What closure buys

Keep bounded search for suggestions and pending premises. Accept an expression only after replay against the independently stated observation. The useful guarantee in `Discovery.lean` is compositional. For any interpretation validating every inventory rule, `Answer.correct` reduces the requested obligations to the listed missing ones. `Answer.closed` eliminates that last premise for a closed request. Neither field constrains the text or the history of selected rules.

[Trial.lean](Trial.lean) checks this on a request for the first projection of a pair of naturals. Even interpreting the goal as existence of a map satisfying the full first-coordinate law, we can prove `Valid` for **any** two strings by supplying the direct witness. At depth one, `request` always picks the first string with the same singleton `used` and empty `missing`. The second rule can be a working fallback.

- Lean rejects `Nat.succ` at the projection type, checked with `fail_if_success`.
- `Prod.snd` passes that type check. The pair (0, 1) proves it violates the requested law.
- Swapping the two projections selects `Prod.fst`, which satisfies the law by reduction.

This is a limit of the evidence, consistent with the stated contract. The trial pins the strings by reduction and manually repeats the expressions in Lean. It passed `lean -EhasSorry Trial.lean` with default budgets. It does not exercise automatic text transfer or audit the import closure.

The direct control supplies one projection and a reflexivity proof. Beyond the shared type and observation, search takes two ordered text rules in this test, a unit key, depth and request per lookup, then the same observation check per accepted result. Consuming the logical guarantee additionally took an interpretation and a validity proof already containing the direct solution. Reordering changed the selected result without changing the request or validity proof. These are input counts for one small case, with no timing or productivity inference.

The smallest repair is at replay. Bind the exact emitted expression once and check the law on that binding, or check an emitted proof directly at the full proposition. Report failure even on a closed route. Keep rule positions for diagnostics if tied choices need explaining. Next test an automated replay of all three orders with fixed imports and observation, requiring only the first projection to pass. No prior involvement with the recipe engine or exposure to competing reports.
