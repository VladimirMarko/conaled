# Alternatives and generality for #1149

## Recommendation

Keep the small library available. Make the binding signature optional for authors who prefer a direct datatype. I could solve the entire stated problem before using any binding operations. The strongest case for retaining them was a separate proof that the direct presentation can use the shared substitution theorem, including under nested peels. This suggests a small library or documentation change first. Give a recipe for moving between an author's tagged variables and numbered slots, including the zero-binder case, with one proved substitution client. This trial shows no need for a new core operation.

## What checked

- Alternative.lean lines 5–19 give the syntax and word denotation, independent of execution. Only the success child changes context. Part names the two fresh variables, and the right injection preserves every earlier variable at every depth. The source at lines 39–45 uses the outer tail twice in different scopes.
- Lines 21–34 and 53–73 implement a different representation. Each emitted value prefixes an arbitrary suffix. Concatenation composes these functions. A peel materializes only the subject for inspection and passes the final suffix to the chosen branch. The head prefixes by cons. The proof quantifies over every free-variable type in Type, term, valuation, variable implementation satisfying the prefix law, and suffix. The lifted valuation discharges the law for every ordinary input, giving unconditional agreement.
- Lines 75–97 compute the required answer on pairs without any syntax or evaluator. The three cases cover zero, one and at least two bits. The final case places u first and reconstructs the entire outer tail as k followed by u. selected proves this formula from the source meaning. checked composes it with agreement. installed obtains the formula through the actual entry proof.
- Bridge.lean lines 5–63 lower every direct term along an arbitrary variable map. The proof requires only that valuations agree along it. Variable index 0 denotes the head and 1 the tail. The checked recovery compares the lower-level interpretation with the actual entry for every pair. Lines 65–79 apply the shared substitution law with arbitrary raw replacements and prove that swapping the free variables computes the answer on the swapped pair. This is one-way semantic preservation. I have no syntactic inverse, cost comparison or two-way substitution theorem.
- Alt.forms is a deployment control. It names seven library declarations from one ordinary provider, including the starter aliases and Prod, applies the imported proof locally once, and installs the result. All language and proof design is ordinary Lean in Alternative.lean. The project check establishes packaging and use of that proof. It supplies no evidence of independent language authoring in forms.

## Strongest concern and separating cases

An entry can use a meaningful yet incorrect source as its entire specification. Controls.lean lines 20–47 omit the inner tail u from the final concatenation. The faulty entry has a universal proof against its own source and passes all three supplied examples. On 011 and 0 it gives 01011 while the required result is 101011. This directly rules out accepting a general compiler theorem, entry name inspection and those examples alone. The request already calls for the remedy. Check the equation for the installed entry against the separate pair formula. Include a nonempty u and a singleton x as inexpensive smoke tests.

There is a second, mathematical pitfall. Correctness for a prefix operation observed only at the empty suffix fails to compose. Controls.lean lines 6–18 give two variable implementations that both agree at that observation. The first discards its suffix, so their concatenation loses a bit. A general comparison for such representations needs a relation stable under the contexts in which an operation is used. Here the all-suffix law works. The ordinary valuation lifting satisfies it by reduction.

## Costs, doubts and next test

The direct syntax avoids Fin 0 extensions and arity evidence in its constructors. Its nested source still exposes several injections for earlier variables. It requires a datatype, two recursive definitions and a correctness induction per language. The optional bridge incurs its own lowering and preservation induction. The observed typing repairs there concern dependent case families, numeric slot elaboration and choosing the lifted valuation. Existing noCases and explicit types solved them. These costs belong to the presentation and Lean elaboration. The binder mathematics works on both.

A discriminating extension would require replacing an open variable by a term containing another peel while interpreting the result in two different targets. Compare the full proof and maintenance burden for direct recursion, the bridge and shared raw syntax. Keep the required observations identical and count imported proof work separately. No timing comparison, human productivity result or general expressiveness claim follows from this run.

## Evidence and exposure

The base supplied was dcf1aa82b4ee92a67a595fc6f17e5eb01cc59177 with unchanged allowed inputs. baseline records initial hashes. I inherited messages on prior coordination including another two-binder task, the setter's hashes, and reports about other work. The decision in this directory exposed conclusions of earlier interface assessments. I saw no other submission, change text or held-out probes. No outside assistance, new axiom, native decision procedure or resource override. Lean 4.35.0, one worker, default elaboration budgets. Agent configuration was not independently measured.

Run from the repository root with the supplied starter and its dependencies already built.

```sh
D=.git/conaled/tasks/1149-smaller/alternative-work
bash "$D/replay" "$D"
```

Run.lean invokes AuthorProject.run. The files names and project-names give both exact entries and their five fields. replay.log and replay-status record a successful run, including six direct samples, both entry inspections and a project sample. Controls and Bridge print selected statement types and axiom dependencies. These focused kernel and CLI checks do not constitute an exhaustive proof audit, import inventory, clean dependency rebuild or compiler certification. See attempts.md for failed attempts, fixes and the initial evidence files.
