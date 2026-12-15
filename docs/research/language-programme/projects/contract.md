# Contract and foundations

**Ship one reusable author workflow now. Keep composition at the level of interpreted programs.** A library can derive this composition even when it cannot compose the local proof obligations. Making those obligations the definition of every model map would exclude valid programs.

## What earns reuse

In `experiments/expressions/scope/words.forms` lines 73–103 the author applies the seed hypothesis to instantiate the body hypothesis, derives agreement on every open tree, then preserves every saved stack. The independent change in `scope/challenge/after.forms` uses the first body result as a fresh argument. This is real reuse beyond notation. The weaving author likewise derived composition by congruence and transitivity (`experiments/held-out-language/author/Trial.lean`, `Preserves.comp`). Lean still provided the dependent family. The direct author dispensed with inspectable arithmetic syntax (`docs/research/language-programme/held-out.md`).

For this prototype expose named declarations, dependent functions, application and explicit checked imports. Document Lean's universes, conversion, inductives, equality and proof checking. `scripts/forms.py` fixes the import and namespace. Allow projects to supply audited libraries without editing that registry. Keep signatures, substitution, models, observations, proofs and lowering in libraries. In particular `transfer` in `Examples/ScopeLibrary.lean` (lines 35–59, namespace `SquareKit.Author`) needs related environments and compatible actions. It derives the open theorem by induction. `Examples/BindingLibrary.lean` already derives semantic substitution for these folds. Neither result needs universal recipe recovery. `experiments/expressions/law/Separation.lean` proves even compatibility on the chosen evaluation graphs can lose exact code.

## A composition test the obvious abstraction fails

Here is a paper counterexample for a symbol with one child binding one slot. Its action takes an endofunction. Let four detailed readings map to three grades by q = [0,0,1,2], then to a binary alarm by r = [0,0,1]. Write p = r ∘ q.

* At the detailed setting, `audit x. body` runs the body f on variants 0 and 1. Return f(0) when the two outputs have equal grades, otherwise return 3.
* At both coarser settings apply the body to 0.

Both graph edges satisfy `Compatible`. If q ∘ f = g ∘ q, both tested grades equal g(0). The second edge uses r(0) = 0. Apply transfer twice with middle environment q ∘ ρ. Thus **every term** respects p given compatible edges for the remaining symbols.

Yet f = [0,2,2,3] and the identity on alarms satisfy p ∘ f = p. Auditing f gives 3, observed as 1. Auditing identity gives 0. Local compatibility for the composite fails. No middle function g can take 0 to both 0 and 1. This refutes automatic composition of the stronger local condition even for surjections. No existing theorem inspected claims it. Reuse `SquareKit/RelationComposition.lean`'s `existentialSquare` on the runs with an agreeing middle and an actual middle environment, as in `Examples/FiniteTheory.lean`'s `Preserves.via`. Keep the middle as data when requested.

## One author trial

Build the above language of variant checks with open inputs, literals, max, let and nested audit. Map literals along q and r. Both maps preserve max by monotonicity. At input y = 2, `audit x. max(x,y)` returns 2 with alarm 0. Compile the detailed semantics to explicit first-order calls for both variants, grade comparison and selection. Preserve the full reading and arbitrary stack tail via `Applications/Stack/Machine.lean`'s `compile_correct`. Separately derive the cheap alarm-only interpretation. Keep a direct Lean author on the same contract. Freeze tooling before an independent author adds a new operation and chooses an observation distinguishing two implementations.

For a new unary operation u with alarm action v satisfying p ∘ u = v ∘ p, test the sharp criterion. All extended terms agree on alarms iff q(u(0)) = q(u(1)). Sufficiency defines the middle operation as q ∘ u ∘ s for the section s = [0,2,3] and applies both transfers. For necessity unequal grades with equal alarm must both be non-alarming, so `audit x. u(x)` exposes the disagreement. Replay the failing table above and the successful swap of 0 and 1. Ask for an independently fixed tree, actual instructions and editable proof linked to the selected source. The 53-declaration receipt in `experiments/expressions/materialize/Receipt.lean` is specific to an earlier selection. Record capture and module trust.

Adopt the workflow for this fragment if authors reuse the open proof and replay without reader changes or duplicating a checker per theory. Compare setup, repairs and recurring obligations separately. If ordinary Lean alone achieves that, expose its library directly and retain forms as an optional presentation. If the new observation needs lost grades, revise the representation.

Static inspection at `1ac4319a4e0f92673cbc029f217cb73d754b6e30`. No builds, trials or checked proof of the proposed example. I inherited coordination messages and the shared brief, saw earlier published work and read no sibling assessment. I also consulted [Felix's comma construction](https://github.com/conal/felix/blob/6f36d28097db7ea5f5df3263db3e8be08f74e490/src/Felix/Construct/Comma/Type.agda) for its explicit comparison arrows and commuting condition.
