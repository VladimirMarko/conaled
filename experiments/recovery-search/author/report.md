# Author trial · list zipper

Keep direct Lean for this task. Retain finite selection as an experiment where an inventory already exists and available facts vary. It skipped an incomplete first route and reused that route after a fact changed. The author had to anticipate both routes.

## Observation and controls

In [Trial.lean](Trial.lean) lines 10–23 the independent input is a split around a selected occurrence. For arbitrary element types and both arbitrary sides we recover the original concatenation and zero-based left length. No decidable equality on elements or uniqueness is needed. Lines 66–68 recover positions 2 and 0 of the same 7 in the same list, plus the singleton case. A first-match decoder would fail position 2. This tests restoration from a split, with no claim about parsing an arbitrary list and index.

I counted source obligations, without timing. All versions need the zipper, operations and theorem statement. The shared engine was supplied.

- Ordinary Lean used one tactic with two definitions and no inventory. Restricting the available rewrites used two more facts (lines 60–64).
- The explicit request chose one route per key, four rules, three premise occurrences, a root key and depth 3. Its emitted proof is also a direct explicit Lean control (lines 41–47, 54–55).
- Selection needed five rules and four premise occurrences initially, including an extra conversion from permutation to length equality. I supplied the split into components, congruence, helper names, parenthesization and local names in strings. The recurring call gives the inventory, depth and root. Discovery selected the complete index branch and assembled the identical proof. Lean inferred implicit arguments and checked the term. Copying or replaying it remains a separate step. I did not supply a semantic interpretation or prove inventory validity.

## Change and checks

I exchanged the available length fact for reverse permutation (lines 35–50). This changes the inventory, leaving Std intact. Explicit selection then reported exactly one missing index. Adding the conversion rule repaired it. Selection with the conversion already installed needed just the leaf exchange and no call change. These savings cost one speculative rule up front. Restricted direct Lean changed one rewrite to the permutation's length equality. Ordinary simp still had the original library available.

Lean 4.35.0 with `-EhasSorry` checked the trial and both copied outputs. A separate process also checked the two actual printed terms with Std alone, using lines 3–20, 54 and 57 followed by their respective unquoted outputs and lines 66–70. Initial name probes missed `List.length_reverseAux` and `congrArg₂`. Both proofs worked on first replay. No full audit performed here.

I saw the assignment, shared brief, frozen engine including sample, repository guidance and prior coordination context. No other drafts or prior work on this zipper. Operator configuration and resource metadata unavailable to me. Next freeze the inventory and ask another author to restore under different local names and several fact inventories. Count edits to templates, requests and replay alongside direct Lean. This would test whether reuse survives changes beyond the anticipated alternatives.
