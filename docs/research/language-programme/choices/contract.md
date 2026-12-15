# #1099 · Contract of a selected argument

Trial an optional independent requirement for a **current** proof. Retain full correspondence with the recovered ordinary expansion for both builds. Make carrying a requirement across edits a separate operation, with a conservative fallback to asking for a new choice. An installation alone cannot supply that operation. Ordinary applications and explicit witnesses remain the cheapest control on the original transfer.

Paths below abbreviate `experiments/expressions/` at `5b5a74ecd6157e74e56b1276267d90e6054f5775`.

## Three accepted edits

In `omit/transfer/via.forms`, follow the body of `across` through its parameters and the lambda binding `t`. Select argument 5 of `chain`, then argument 6 of `cross` (one-based). Require precisely `cb t`. The local context begins with `t, other, ed, cd, cb` from innermost out. The projected proof argument is `app (bvar 4) (bvar 0)`.

I ran the existing offer including both installed checks on three variants. Each passed without a reference. These are counterexamples to stronger proposed guarantees, consistent with the existing contract.

* Exchange the two equally typed parameters `cb` and `other` and switch the use to `other t`. The entire resolved proof is unchanged. I separately ran Inspect on the ordinary build against the original `ordinary.forms`. It passed the reference correspondence test and failed only the final parsed-entry comparison with “reference differs in entries or names” (`reuse/Inspect.lean:19–24`). A requirement on the **moved parameter** fails here. A requirement on the **ninth parameter** passes. The edit could also be simultaneous alpha-renaming. Exactly the same before and after files permit both accounts.
* Insert an equal-typed `twin` immediately after `cb` and use `twin t`. The old index pair still matches. The intended `cb` moved to 5, and `t` stayed at 0. A tool that shifts every index by one would also be wrong. If the new binder is placed *inside* the lambda before the call instead, both original indices increase by one.
* Write `H` for the first crossing using `cb`, `J` for the second, and `K` for the first using `other`. Let `;` mean chain. Wrap the original body as `H ; (symmetry H ; (K ; J))`, retaining the old body in the final parentheses and editing its witness. The outer chain, its endpoints, the selected path, both heads, all selected arguments, the original telescope and even the whole first crossing still match. The retained call now uses `other`. The original reference failed at `across`. The same final file could have arisen by keeping the original first crossing and editing only the right branch. A fixed-path test is correct for the latter intent and falsely accepts the former. Count, equality, first match and a more exact test of that first crossing cannot resolve the history.

## Smallest contract worth testing

1. Independently supply or approve a declaration key, type or value field, a route with distinguished lambda body/domain and ordered application slots, and the constraints at that route. Check each requested step, including the intended heads and arities where selected. Require a successful lookup for every request. Unknown declarations, empty bodies, wrong contexts, short applications and failed projections must fail. Comparing two optional results can silently accept two misses. `omit/omit.py:50–103` deliberately skips missing locations for diagnostics. Its coordinate map cannot be the acceptance rule.
2. Resolve in the **actual preceding globals and lexical context**. Compare the chosen proof as a syntax tree with ordered levels, applied arguments and indices. Record any selected binder identities from source as well. An expected open term checked in the empty context or re-resolved solely by spelling after an edit cannot certify the same owner. Track its free binder dependencies and, if required, their domains. A user protecting the operation's implementation must also select its body or a sufficient independent semantic contract.
3. For an edit, identify the old and new source and retain evidence for the selected call and its referenced binders. For a supported edit derive the residual path(s) and context embedding from the edit. Require order or a checked admissible permutation of dependent domains as applicable, with distinct retained owners. Compare the new selection with the transported requirement. Recheck the edited proof. With no justified destination, retire and report the unsatisfied requirement. With several, require an explicit decision about which copies inherit it. A typed-in new path supplied by a reviewer counts as a new choice. Do not silently drop the old requirement. For an initial trial, requesting a fresh choice whenever relevant correspondence is missing avoids needing a general source editor.
4. For the existing grammar, a proposed Lean lemma can derive installation fidelity by inversion of `Corresponds` to get `Reflects` for the selected written proof, then `Resolves.complete` from the empty outer context. Deterministic selection on the resolved expansion therefore returns the same successful result on each projected installed body. Require the same draft, expansion, imports and independently fixed request for both. No new per-term preservation field is needed. If two separate selectors are implemented, check their agreement or explicitly compare both to the independent request. This derivation is a proposal, not an executed proof.

## Evidence and trust

* `omit/verify.py:24–100` checks original calls against drafts using the shared Python parser. `reuse/assist.py:57–75` drives builds and captures the files. `reuse/Suggest.lean:5–25` recovers names and drops constant levels. The independent check matters. `correspondence/Reader.lean:44–69` folds applications left and wraps parameters into both type and body, so source positions need translation. One parameter-domain request may have two installed destinations.
* Inspected kernel results `reuse/Choice.lean:7–18,74–85` restrict fills and establish correspondence for supplied entries and snapshots. `reuse/Inspect.lean:33–60` gives equality of projected bodies of written proofs. `correspondence/Source.lean:17–48,94–108,118–154,166–179` fixes the resolution rules and pins imported definitions and theorem interfaces. Generated `compute` proofs lack a compared body. `SquareKit/Internal/CoreSyntax.lean:24–63` forgets binder labels, retains ordered levels and indices and already provides lifting under nested syntax and compositional renaming. It supplies no evidence that a proposed map follows a concrete edit. The host still owns parsing the shorthand, binding snapshots to builds, running the comparisons and retaining the approved request. A reviewer decides whether a first installation is desirable. Recording that installation only protects subsequent agreement.
* `SquareKit/DependentTheoryMaps/Site.lean:8–35,223–299` and `Examples/ScopedSites.lean` prove exact rank and enumerate descendants for **free uses under the specified substitution**. The closed proof hides its bound variables. A bridge must open the context and relate the selected argument or call to those uses. Even one descendant need not preserve the actual proof. Renaming can merge variables. The byte edit ambiguity in `docs/research/text-replacement.md` and the relative paths in `named/UseTable.lean` are relevant precedents with different observations.
* The existing resolver assigns `[0]` to `splitBit` and `[]` elsewhere. No general polymorphic claim follows. Exercise `universe/Check.lean:9–45` separately or supply a checked bridge to its request map. `universe/Library.lean:7–12` gives equal functions using different second levels. Also keep the inferred endpoint control in `omit/cases.py` (loose) and `semigroups/laws.forms:10`. Conversion admits `afterMap` while a selected nested endpoint must reject it. The transfer's `cb t` is already explicit. It alone does not test inference.

A useful freedom is allowing a different proof of the second crossing while preserving the selected first one. The same flexibility permits an unapproved rewrite of the implementation of `cross` beneath an unchanged reference. Root selection in `scripts/InspectEntry.lean` similarly checks five names only. Require a separate full reference for exact agreement of all ordered entries and labels. Neither route closes over arbitrary imported dependencies. For the transfer, the earlier 674 normalized bytes buy that stronger check. Compare the local request with writing the few important arguments explicitly, and charge human approval and edit evidence separately from generated storage. No cost advantage has been demonstrated here.

## Reproduction and limits

Independent contract assessment only. I saw the issue, brief, inherited coordination and published earlier results. No prior role in this design or exposure to other current reports. I used Lean 4.35.0 in a private directory with existing dependency objects read only. I compiled the private support and examples directly. No shared build, exhaustive audit, new theorem, editor or marker checker. The first two edits filled 12 arguments each and the wrapper filled 28. The respective paired inspection times were 5.427 + 5.440, 6.406 + 6.000 and 5.650 + 6.300 seconds for single runs, with startup included. They measure no incremental cost for local requirements.

From the project shell with the experiment prerequisites already built, run these commands. The two extra reference invocations should exit 1 for the distinct reasons above.

```bash
set -eu
p=5b5a74ecd6157e74e56b1276267d90e6054f5775
d=$(mktemp -d)
echo "$d"
r=experiments/expressions
for f in lean-toolchain scripts/forms.py $r/correspondence/{Source,Reader}.lean $r/reuse/{Choice.lean,Inspect.lean,Suggest.lean,assist.py} $r/omit/{omit.py,verify.py,transfer/via.forms,transfer/ordinary.forms}
do git show "$p:$f" > "$d/${f##*/}"; done
export LEAN_PATH="$d:$PWD/.lake/build/lib/lean:$(printf '%s:' "$PWD"/.lake/packages/*/.lake/build/lib/lean)"
cd "$d"
lean --version
for n in Source Reader Choice; do lean -j1 -EhasSorry -o "$n.olean" "$n.lean"; done
sed -e 's/(cb /(@ /g' -e 's/(other /(cb /g' -e 's/(@ /(other /g' via.forms > swapped.forms
python3 omit.py swapped.forms --offer "$d/out"
sed -e '/^    (cb (all /p' via.forms | awk '/^    \(cb \(all /{if(++n==2) sub(/cb/, "twin")} {print}' | sed 's/(cb t)/(twin t)/' > capture.forms
python3 omit.py capture.forms --offer "$d/cap"
python3 - <<'PY'
from pathlib import Path
s=Path("via.forms").read_text()
a="(via meet (forward (ab t)) (reverse (cb t)))"
left=s.index("(via join")
old=s[left:-3]
assert old.endswith(")") and a in old
bad=old.replace("(cb t)","(other t)")
wrap=f"(via join (first {a}) (next (via join (first (symmetry A (a t) (c t) {a})) (next {bad}))))"
Path("wrap.forms").write_text(s[:left]+wrap+s[-3:])
PY
python3 omit.py wrap.forms --offer "$d/w"
for m in out w; do
  lean -j1 -EhasSorry --run Inspect.lean "$m/draft.forms" "$m/expanded.forms" "$m/ordinary" ordinary.forms || test "$?" = 1
done
```

