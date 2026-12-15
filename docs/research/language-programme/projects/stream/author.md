# Who chooses the transition?

## Recommendation

Try the indexed presentation alongside an ordinary Lean scoped fold. Keep the
draft project service unchanged for a first trial. Make a residual usable by
another client before rendering it. Count this as authoring a language by
observations only if the author can define the choices and their evolution,
connect them to the grammar and prove a consequential local law in the author
source. Selecting an imported complete parser with a proof of its own behavior
would demonstrate project assembly alone.

The strongest reason to try it is that the library already distinguishes
decisions a caller can observe. In `Examples/IndexedParserComposition.lean`,
`retainedChoice` survives restriction with one empty factor. The theorem
`resetting_cut_fails` rules out returning the standard empty list even though
both answers recognize the empty word. In `Examples/ExactParserRewrites.lean`,
`surrounding` uses a site twice under concatenation, star and restriction.
The proof reuses a local transport law. These are useful controls for the
actual author program.

## What should be editable?

| Owner | Work to expose and check |
|---|---|
| Library | Supply witness constructors, isomorphisms, typed holes, binding and renaming operations, eliminators, bounded iteration, and generic preservation theorems. Allow explicit arguments and named specialized lemmas where inference is awkward. |
| Author | Define the open components, which occurrence uses which local definition, how replacements nest, the initial memory, what is observed now, and how a consumed symbol changes memory and the residual. State which successful alternative, split and empty factors are selected, including how retained operands see memory. Apply the local laws to these definitions and install the execution and claim. |
| Project service | Resolve imports, elaborate, replay, check declaration selection, run a named command and retain evidence. Keep grammar, policy dispatch, binding interpretations and proof search specific to this parser outside the translator. |

The existing stock policy is real semantics. In `Applications/Languages/Parser.lean`,
`Decision.sum` prefers a successful left operand. `Parser.derive` puts the
empty-left split first and chooses an empty prefix of nullable factors for
star. `IndexedCompositional.lean` fixes these decisions in `rule` and `step`.
A free memory field on a driver does not make these nodes customizable.
A bounded first implementation can place new transitions at an explicitly
designated open component and reuse the surrounding stock operations. Say
which choices remain fixed. If the desired changes act inside a constructor,
expose that local rule and redo its compatibility proof. Do not attribute a
new policy to `source_compatible` or `target_compatible` without such a bridge.

The draft `forms.py` supports named definitions and proofs, application,
typed functions and dependent quantifiers. Case analysis can use library
eliminators. `fresh` disallows rebinding a visible name. Project imports and
host lambdas alone cannot demonstrate object-language scope. For example,
`experiments/expressions/scope/words.forms` authors the depth function,
references to recent and outer variables, the two handlers and their local
laws. Ask for comparable evidence here. In particular preserve the distinction
between a repeated reference to the same binder and two equal-valued binders.
Record any indices, substitutions or casts still supplied manually.

## A real interface constraint

`Examples/BindingLibrary.lean` takes a single small carrier in `meaningOf`,
as does `transfer` for each carrier in `Examples/ScopeLibrary.lean`. Even on
a small alphabet, `Parser P` and `WitnessTrie P n` live in `Type 1` and vary
with the witness language. A fixed small carrier for that fold cannot simply
be instantiated with these families. Compare a typed ordinary fold or an
explicitly justified encoding, and charge any conversion to that route.
`Large` already exists in `Examples/WordLibrary.lean`. The draft expression
grammar does not impose the entry's small-type restriction on every definition.

For a fixed small alphabet and fixed witness language P, a command can return a small
dependent pair of a word w and an optional decision in P w, together with
remaining depth. Require the word to match the request in the specification.
Alternatively expose a display projection backed by a separate exact theorem.
Keep the indexed successor in the library. Export an operation which advances
a prefix, and let an independently defined consumer resume that returned state
on a suffix in the running program. Compare with uninterrupted execution for
all admitted splits, including empty chunks. A head and a counter alone cannot
demonstrate resumption. Separate exhausted input budget from a negative decision
and from malformed arguments. At zero budget the head is still available.
`RetainedSnapshot.query` illustrates a bounded option, while
`WordPathObservation.wordPath` packages an exact decoder. Neither supplies
that streaming client. Revisit the command interface if the consumer actually
needs to exchange large states across commands and no adequate small
representation has been shown.

## Check the installed choices separately

1. Freeze both routes' libraries, adapters, toolchain, source and assistance
   rules before selecting the later task. Keep ordinary Lean independently
   runnable with the same meaning and controls. Replay emitted modules and
   their order, pin library contents separately and audit the generated
   declarations and dependencies. Draft `forms-project.py` compares translation
   bytes and recompiles. Identical translation bytes can import changed
   implementations. Printed axiom dependencies alone do not check intent.
2. Check the root and all five constants using the draft `InspectEntry.lean`.
   Then inspect the elaborated installed definitions against an independently
   written expectation for the policy application and the ordered occurrences
   under each binder. Follow aliases to the actual use and check implicit
   arguments where relevant. Preserve binder or occurrence identity before
   evaluation. Redirect a policy reference to an equal-valued definition and
   redirect one occurrence to a same-typed equal-valued neighbor separately.
   Keep the five names fixed. Each change should fail its own selection check
   even when evaluation agrees. A hand inspection is evidence for that instance
   only. The entry proof also leaves command parsing and display unchecked.
3. Independently check the mathematical execution claim. Compare full decisions
   on admitted continuations and use `Decision.test_correct` for forgetting
   to inhabitation. For a regex interpretation use `ParserBridge.lean`'s
   `witnessLanguage_correct` once the index is identified. Keep a separating
   exact decision even when recognition agrees everywhere. Require agreement
   for arbitrary typed replacements satisfying local exact agreement at each
   declared depth and relevant memory, then instantiate repeated and nested
   uses. `IndexedCompositional.contextual_exact` in `ExactRewrites.lean`
   covers stock source terms with decidable alphabet equality. For arbitrary
   trie leaves under the stock algebra, try `WitnessTrie.ext_lookup` followed
   by `Term.fold_bind`. Use `Term.bind_assoc` for nesting. This proposed
   argument gives no equality of unobserved memory or of binder identities.

The decisive evidence is a fresh author completing the changed transition,
its local proof and the resumed client without edits to frozen host code.
Compare setup separately from later edits, failed attempts, diagnostics,
assistance, replay and audit work. Prefer the ordinary route for this task if
the other route only moves the new language into adapters. Retain a separate
observation interface if it lets authors change local transitions while
inheriting the open-context and resumption proofs.

## Evidence limits

Source inspection at `7ea99c644583ec8d11d61971c53b54927a667c94` and the
five manifest-matched private #1107 drafts. No builds or new proofs.
The #279 author trials tested extending an exact observer at two words.
They did not test authoring transitions, changing memory or selecting bindings.
I saw the shared brief and coordination history, no other assessments or
held-out task. The proposed tests and encodings remain unverified.
