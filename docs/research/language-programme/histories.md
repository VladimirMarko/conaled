# Who defines a language of experiments?

[Issue #969](https://github.com/VladimirMarko/conaled/issues/969)
asks how far an author can go with functions and a library. **Keep
the expression reader and test its meanings against independently
specified ordered histories.** The author can already define a
class of programs, prove a simulation for every member and exclude
a particular unwanted computation. The next question is whether the
simulation preserves the intended observations. Retain scoped data
for questions about what the author wrote.

## Independent assessments

Three fresh contexts received the [same task](../../../experiments/expressions/histories/brief.md)
at `f7d88375780f5ffea80de64e159d4041ee9c7480`. Each saved its
report and experiment before comparison. They shared project
examples and some inherited coordination context. No evidence of
model diversity or fresh-author usability follows.

* The [contract assessment](../../../experiments/expressions/histories/contract/report.md)
  proved preservation under all compatible operations in a fragment
  with return and sequencing. Its blue-only relation allows a second
  interpreter to discard every input and return blue even on red.
* The [author assessment](../../../experiments/expressions/histories/author/report.md)
  supplied its own relation on histories, sequencing and choice
  proofs. The same continuation type admits `reset`, which replaces
  the incoming history with the empty one.
* The [alternatives assessment](../../../experiments/expressions/histories/alternatives/report.md)
  proved hiding for all programs of a scoped grammar in Lean. It
  found an obstruction to pruning early. A prefix offering false
  then true and one offering only false agree on their first result.
  With a continuation failing on false and emitting on true, only
  the former succeeds. Keeping just the first prefix result cannot
  implement this observation compositionally.

These are different failures. Constraining the programs cannot rescue
an indiscriminate observation. Preserving a final observation on its
own need not supply a way to compute it at every intermediate step.

## A check after reading the reports

I extended the [author input](../../../experiments/expressions/histories/author/trial.forms)
with [ordinary declarations](../../../experiments/expressions/histories/extension.forms).
No reader or library edits were needed. For a fixed answer type R,
a failure answer z and a binary choice operation j, a term takes
two history updates, a continuation and an incoming history. The
author supplies the following class.

* `Generated R z j p` means p belongs to **every** predicate closed
  under returning a bit, either event returning a bit, failure,
  ordered binary combination and binding. Binding requires membership
  of the first computation and of the body at each Boolean argument.
* `allGenerated` instantiates the predicate with simulation. Compare
  appending red and blue with skipping red and appending blue. On
  related inputs and continuations giving equal answers on equal bits
  and related histories, answers agree. Failure uses the same z on
  both sides. Choice uses the same j. No algebra laws on j are needed
  here. The relation `erases` is itself specified by closure from
  empty histories under skipping red and matching blue.
* `member` constructs a derivation for an alternative between a
  private event followed by a public one returning the bound bit,
  and a public event alone returning red. `through` gets simulation
  by the general theorem. The original `doubled` checks two successes
  with a counting observer.
* `stable` tests another predicate. Use words as answers, the
  singleton blue word as failure and left projection as choice.
  Set both history updates to identity. Every generated computation
  started at that word returns it whenever the continuation returns
  it there on both bits. `reset` fails for the continuation reading
  the history. In `excludes`, membership implies the singleton differs
  from itself. This rules out the proposed reset at that instance.

The closure condition quantifies over predicates on semantic functions.
It provides a usable induction principle in Prop. Equal functions
cannot be separated by this test. Nor does membership for a particular
R, z and j choose one syntax uniformly across all such triples. The
proof never inspects a source tree or implements syntactic substitution.
Even a left projection is a possible j. Exact branch observations need
their own instantiation and argument.

## What to preserve independently

The [direct control](../../../experiments/expressions/histories/alternatives/Branches.lean)
evaluates a finite program in a Boolean environment to an ordered list
of pairs of event histories and results. Choice appends. Failure has
no outcomes, including no failed history. Bind evaluates the body
once per result, extending the environment and prefixing each later
history. Event emission returns true. `preserves` proves that filtering
each successful history gives the result of interpreting private
events as empty words, for every program and environment. It uses
`distribute` for arbitrary lists and continuations. A private event
followed by a public event and a public event alone witness loss of
information. `no_recovery` rules out a left inverse on all runs.

The two experiments make different choices. The author can emit and
return either bit. In the control, follow emission by a return to set
the result explicitly. The control can test a slot. The author's
library offers no general Boolean case operator under the names used.
Host continuations can pass the bit along without offering such a test.
Compare a common grammar explicitly before treating them as two
implementations of the same language.

| Route | What the author can change | Work still charged |
|---|---|---|
| Functions and closure | Constructors, handlers, relations and local proof rules | Lean binding, elaboration, conversion and the exported carriers. A proof for each construction, plus correspondence to an external observation. |
| Scoped data in a library | A binding signature and algebras for its trees | [Raw substitution](../../../SquareKit/DependentTheoryMaps.lean) provides lifting and composition. Sorts, admissibility and semantic substitution remain. The tree lives in Type 1. |
| Direct Lean | Indexed syntax, recursion and all observations | The control fixes its grammar in Lean. A change to that grammar needs host code and proof maintenance. |
| Specialized readers | Programs, operations and interpretations allowed by the format | [Settings](../../../experiments/interpretations/Settings.lean) fixes the stages. A fixed finite result table cannot enumerate histories of unbounded length across all finite programs. |
| Compile both Boolean cases | An implementation may replace a continuation by two branches | `split` proves the local equation. Lowering, cost and primitive compatibility on all related inputs for [eval_related](../../../SquareKit/FirstOrderComparison.lean) remain open. Expanding branches can double code at each bind. |

Binding a choice once and using the result twice yields two correlated
outcomes. Substituting the computation twice can yield four. Limit
simultaneous substitution to values for this comparison. A continuation
returning its argument and one testing the argument and returning the
corresponding literal can denote the same function. Keep resolved
slots separately when the distinction matters. Keep named proof
references as data as in [simultaneous choices](assignments.md).
Replaying the same translator can miss a consistent [binder error](binding.md).

## Next decision

1. **Check the common observation first.** Express successful runs
   by a right fold, using composition for ordered choice and identity
   for failure. Prove that the author's erasure relation agrees with
   filtering. Recover exactly the ordered list of history and result
   pairs from the fold for the common fragment. Use an independent
   grammar or specification and quantify over programs. Include
   failure after an event, duplicates and two different results
   associated with different histories. Swap just the results as a
   negative control. Count any generic eliminators missing from the
   frozen exports and separate the direct Lean bridge from author work.
2. **Compare binding when inspection matters.** Test a scoped signature
   with binding counts zero and one for sequencing. Require value
   substitution under two binders, a capture mutation and a syntactic
   distinction invisible to the function. Retain the function route
   for meaning even if it loses source distinctions. Investigate the
   two-branch lowering only after fixing the observation contract.
3. **Test change with fresh authors.** Freeze generic exports, task,
   assistance and measurements before an independent setter chooses
   a private change to the observation. Require a pair of histories
   equal under hiding and separated by the new observation. All
   examples in the reports are public practice. Give separate authors
   the same baseline task and then the same change. Record setup
   exports, author declarations, proof cases, failed attempts, help,
   elapsed time, changed old definitions and replay cost separately.
   A new setting-specific export, assuming the desired conclusion,
   accepting a broken association or silently restricting the class
   defeats the relevant claim. Preserve negative results.

These are library and implementation experiments. None requires a core
notion of model or a new compiler hint. Translation to Lean through a
categorical target remains a separate long-term goal.

## Replay

From the project shell run

```bash
lake build Examples.ExpressionLibrary
d=experiments/expressions/histories
python3 scripts/forms.py check "$d/contract/probe.forms"
python3 scripts/forms.py check "$d/author/trial.forms"
out=$(mktemp -d)
cat "$d/author/trial.forms" "$d/extension.forms" >"$out/Expanded.forms"
python3 scripts/forms.py emit "$out/Expanded.forms" >"$out/Expanded.lean"
python3 scripts/forms.py replay "$out/Expanded.forms" "$out/Expanded.lean"
lake env lean -EhasSorry "$d/alternatives/Branches.lean"
```

The reports preserve the initial assessments. The contract log
extracts the axiom results. The published direct control gives the
scratch theorem `noRecovery` the name `no_recovery`, names the pruning
example, adds a visible run and omits diagnostic prints. The author
files retain unused parameters. Inspect the generated Lean for the
exact types and proof arguments.
