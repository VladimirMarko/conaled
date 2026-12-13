# Can an author change what a dependent packet carries?

At [149ef7f5](https://github.com/VladimirMarko/conaled/tree/149ef7f56b52eacda678efcc7526f7132eac154c),
[#902](https://github.com/VladimirMarko/conaled/issues/902) asks whether selection independent of the index forces an extension of the language or categorical compiler. The programme wants authors to change mathematics while retaining inspectable evidence. The [baseline](README.md) compiles one fixed constructor, which admits an implementation that simply copies the index. Try a second input or a new selection that permits both 0 and 6 in Fin 8. Preserve actual native typing, exact target quotation, selected data for arbitrary admissible environments, all stack tails and the original client. Freeze the original bridge, checker and stack compiler. Compare direct Lean with ordinary FirstOrder and propose changes only with evidence.

Three independent questions separate adequacy, author effort and generality.

1. Contract. Trace the dependent judgments. What would demonstrate that quotation, execution and the source agree? Identify false positives and how to expose them.
2. Author. Independently implement an isolated Lean experiment adding the selection. Exercise it on the two examples. Record setup and changes, proof reuse and limitations. Aim for checked execution and explain any missing link.
3. Alternatives. What alternative design can preserve selected data with different assumptions? Inspect evidence beyond the local implementation. Give a test that distinguishes the approaches.

Inspect Examples/LanguagePacket.lean, Examples/DependentPairSharedClient.lean, FirstOrder.lean, Applications/Stack/Machine.lean and related clients. Agents may run focused Lean probes against the pinned build in their own private directories. Save initial reports as contract.md, author.md and alternatives.md respectively. No changes to the checkout, tracker actions, contact with other agents or reading their reports. Identify prior exposure and the limits of all evidence. Fresh contexts do not ensure model diversity.
