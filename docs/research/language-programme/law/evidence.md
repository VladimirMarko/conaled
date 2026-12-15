# Which proof feeds the recovered action?

Retain the ordinary emitter, the independent scoped tree reader and the binary target. Try a fixed, resolved interface for a named handler and an explicit law, alongside the finite grammar. The strongest reason is that `family/Expansion.lean` already derives recovery from preservation for every small carrier. The proof is independent of the syntax of the handler. The argument of `family/Client.lean` checks the installed lowering itself, including compound weakening. Both benefits would be lost by treating a successful run of a second interpreter as the certificate.

## What needs to be linked

In `experiments/expressions/family/ReadPlan.lean`, `collect` skips proofs when building the selection table. The earlier `firstError` still checks them. The selected `Plan` carries only a tree and a recipe. In `correspondence/Source.lean`, `Reflects.unique` fixes references in explicit source bodies up to the projection of binder labels. Imported theorem interfaces and closed `compute` statements make weaker commitments. None of those checks inspects a later Lean client's choice of proof.

I tested this distinction on `family/trial.forms`. I added two proofs of word reflexivity, one by `same` and one by chaining it twice, and a theorem `chosen` calling one of them. Both projects compiled, passed their own checks and produced byte-identical 236-byte selections. Both installed clients checked. Crossing the first source with the second installation rejected at `chosen`. Then, with the first project fixed, I composed `Installed.execution` with congruence on the output pair, once using `chosen` and once citing the alternate proof directly. Both clients proved the same all-input, all-tail theorem with identical axiom lists. Their printed bodies exposed the different calls. This tests a redirection in a downstream proof. It does not test a recovery law or demonstrate any unsoundness.

Use three checks in the trial.

1. Freeze the blue wrapper applying the designated handler to precisely the binary operation, seed and fresh-slot function. Check the resolved wrapper, both interpretations, input order and named run against the independent interface. Keep explicit weakening. Read the program without reading the handler algorithm.
2. Require an explicit authored proof referring to that handler in its claim. Prefer a fixed authored application of a generic library theorem to the handler and the chosen proof, so ordinary structural validation covers the use site. If recovery lives in Lean, keep a single inspectable specialization applying recovery to the root-qualified handler and law. Check that application's projected constant references separately or state that the fixed client remains trusted for this choice. A proof parameter ignored by the consumer provides no evidence of use.
3. Form the recipe from that installed handler on constructors. Prove the local equation on arbitrary children using the supplied law, then use it in the bind case of `encoding` in place of conversion. Recover exact installed open code and direct meaning before applying `Plan.executes`. Cross two programs including nested scope with two counts. Change only the active wrapper to use a different handler, only the proof argument to a same-type alias, and only the supplied tree. Expect the corresponding stale comparison to fail even when output agrees. A newly requested valid choice should succeed.

The installed handler supplies the action semantics in this proposal. The independent reader still checks its identity and the program, without independently interpreting an arbitrary helper. The finite reader remains useful for that stronger syntax-based check. A second option for one code/value pair is `Examples/ScopeLibrary.lean`'s `Compatible` and `transfer`. It avoids quotation and the all-carrier proof, but gives no universal recipe for another model. An author who starts from a recipe can instead interpret it directly and derive the law by `Recipe.related`. Requiring that second representation from every author would duplicate the proposed fold.

## Cost and replay

I checked a separate Lean control using `family/Family.lean` and `Applications/Stack/PrimitiveCalls.lean`. Use a single bind seeded at the first input. Apply `.body` to `.seed` repeatedly, giving exactly n body nodes. For every n and stack shape, `calls_compile` gives the following counts of binary primitive dispatches on compiled `Plan.code`.

| Scoped body | Dispatches at n = 6 | General count |
|---|---:|---:|
| `.cat .here .here` | 63 | 2ⁿ − 1 |
| `.outer (.input true)` | 0 | 0 |

The first code term duplicates the previous argument and adds one call per step, giving the recurrence by reduction and the formula by induction. The second drops that argument. Even the first recipe is linear. This control isolates duplication during open-code construction from recipe size. Dispatch counts exclude structural instructions, append work, physical sharing and time. For #609, compare the same fold and count with explicit target lets and require a separate value and tail comparison if the code changes. Measure source and proof work, selection expansion, open code, dispatches and replay separately. Compare an unrolled grammar case on the same programs and separate support compilation from recurring per-project work.

The family driver's successful check and serialized choice remain premises of `Installed.correspondence`. The #1024 `materialize/Receipt.lean` closes a different selection for 53 declarations. Reuse its reading and validation stages if closing this example, then establish the new selection and specialization explicitly. For #481, retain the capture and dependency assumptions. The hidden-helper control in `materialize/controls.sh` shows how equal directly queried wrappers can conceal different input construction.

## Scope

I inspected revision `76fcc53f6b241d6238974287931903df8f1859c7`, the shared brief, pinned issue and prior published trial descriptions. I had no other current assessment or prior role in this trial. I ran isolated Lean probes with existing imports and `-EhasSorry -j1`. The cost theorems concern family plans, independently of any future installed fold. No full build, exhaustive audit, author study, timing comparison or replay of the materialization experiment was performed here.
