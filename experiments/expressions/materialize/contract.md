# What a successful replay proves

Contract assessment for #1024 at `455e9549af677441cb30d77261788f10cef1dd31`. Paths to the checker and client below are relative to `experiments/expressions/correspondence/`.

## Recommendation

Retain the ordinary route and the independent reading. Prove a closed equation for the validator on one captured project, including the actual selection. Retain the named lowering and execution proofs. A finite table of requested records suffices for the existing validator. A stronger claim about the meaning of imported definitions requires additional evidence. I changed a dependency in an isolated copy and observed two successful checks with distinct printed tails.

The strongest reason to keep this design is that two different checks already compose. `Reflects.unique` in `Source.lean` lines 147–153 fixes ordered explicit references, even in proof bodies. `Client.lean` lines 30–59 connects a particular program to its independent interpretation at all input words and typed tails. The proof redirection in `replay.sh` lines 43–50 preserves execution. Conversely, matching source patterns alone cannot determine a helper's meaning. Each check covers an observation that the other misses.

## Which inputs matter

The pinned `experiments/expressions/scope/words.forms` has 6,486 bytes, 57 use names and 53 declarations. Its SHA-256 is `ff64e5406a712316f0fc4fd07c59a90bd592698b7bf2275f9c42751c1e9db8c1`, a reproduction aid. Supply the complete bytes to the theorem.

* Capture `Examples.ExpressionLibrary` independently before adding the project path, as in `Check.lean` lines 7–12. Query it for all 57 `SquareKit.Author` names. Query the live project for those names and all 53 `AuthorText.user_…` names. Retain the lookup keys and missing results. Derive the queries from the checked reading. Require a faithful lookup for each key, including unused imports. Equality between two tables both chosen by the producer cannot establish agreement with an independently specified reference.
* Imported definitions use the supported whole record including hints, safety, binder names and levels. Imported theorems use name, universe parameters and type. `Source.lean` lines 92–116 and `SquareKit/Internal/GraphArtifactEquality.lean` lines 19–45 and 70–89 separate these observations. Unsupported metadata can prevent reflexivity of the comparator. Do not infer a successful check merely from record equality.
* For authored entries, keep kind, qualified name, monomorphic singleton status, definition safety, projected type and explicit body. Preserve ordered applications, multiplicities, levels and binder indices. Forget local labels only in the supported core projection. Parameterless proof search checks a statement and the presence of a proof, with no explicit body choice to preserve. `Source.lean` lines 155–223 also check freshness and the evolving prefix. A reordered table can implement the same lookup. A reordered source can change resolution.
* In a private Lean experiment I proved `check_visible`. Given `readFile bytes = some es`, equality of live lookups on every `e.key.2` in `es` and of base lookups on the use entries implies equality of the two complete `check` results. The proof splits `testEntry` by entry kind, inducts over `firstError` with arbitrary initial globals, then rewrites the common reading in `check`. Lean reported only `propext`, `Classical.choice` and `Quot.sound`. This proves sufficiency of finite lookup agreement. A more compact field projection needs its own preservation argument or an explicit capture assumption.

## Closing the implication

For the first project, set `c` to `⟨.once, 53⟩`. Check `AuthorSource.check capturedBase capturedLive currentBytes = .ok c` and `c.variant = _root_.selected`. Apply `Correspondence.correspondence` to both proofs. Keep the closed equation visible, since `Reader.lean` lines 144–160 alone do not state the count. Also retain the actual lowering equality from `Client.lean` lines 39–40. The execution consequence is `((x ++ y) ++ x) ++ (x ++ y)` with exactly the supplied tail, for all inputs. Neither a runtime choice file nor evaluation of the driver supplies either proof.

If full reduction is expensive, compose equations for the reading, each successful entry under its actual prefix, the count and the branch tests in order. For the second variant also discharge the failed first test. A witness for token boundaries and grouping must recover the same reading or state a different specification. Check maximal identifiers, delimiter balance, complete consumption, UTF-8, the 128-step term budget and the special closed proof rule in `Reader.lean` lines 9–68. A witness that splits `xy` into two names without a delimiter is invalid. The graph capture in `Examples/GraphTranslationValidation.lean` lines 164–199 illustrates literal records and separate reduction lemmas. Host lookup, quotation and association with the installed objects still need to be trusted.

For exact file identity, separately prove equality between the independently supplied bytes and the evidence's bytes, as the string route does for its input in `Examples/ReplayText.lean`. A successful reading forgets whitespace. Even an equation about the old reading could typecheck by conversion at another input with the same result. Prepending space, tab, CR and LF should invalidate the old byte equality while allowing fresh replay. Cross the original and redirected `reads` proofs between the two individually accepted projects with the same tag and count. Expect rejection at `reads`. Retain the well-typed wrong slot at `finish`, direct `nilIndex` change and changed variant controls. These are proposed replay tests based on the pinned script.

## A dependency change that survives the checks

I compiled two private variants of `Examples/WordLibrary.lean` line 51. In both, replace the definition by

```lean
def hiddenTail (w : Word) : Word := w
def pushTail (w : Word) : StackOf singleTail := (hiddenTail w, ())
```

Change only the first body to `[]` in the second variant. Use the first variant for the reference in both runs. Compile the identical translation of `words.forms` in each environment. Add diagnostic calls to `pinned` on both names in the driver. Run the original checker and client as in `check.sh` with separate directories.

| Live library | Wrapper pinned | Helper pinned | Validator | Displayed word | Displayed tail word |
|---|---|---|---|---|---|
| First | true | true | 53, once | 01001 | 11 |
| Second | true | false | 53, once | 01001 | empty |

Both clients compiled. The file imports `pushTail` but never mentions `hiddenTail`. The call at `Client.lean` lines 62–63 constructs its input tail through the wrapper. Execution correctly preserves the supplied tail in each case. The observation changed before execution. This is a counterexample to inferring identical displayed output from direct validation and the universal execution result. To assert this specific display, separately check the concrete tail constructor against the intended value or supply that value independently. To assert dependency identity, independently pin the relevant closure. Adding a check of the helper detects this example alone.

## Scope

This supports the distinction in #481 and #489 between capture, selected artifacts and execution. It leaves production reuse with #222 and provides no general computational backend for #907. No full replay proof or cost comparison was attempted here. The experiment used local prebuilt dependencies, private one-thread Lean processes, the pinned source and a modified fixture. It checked the helper control and the finite observation lemma without a fresh dependency rebuild or exhaustive audit. The earlier control cases were inspected. I had the shared brief, coordination history and published #1021 evidence, with no exposure to other #1024 assessments.
