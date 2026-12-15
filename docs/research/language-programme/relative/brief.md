# Can a compiler recover operations that use equations?

Design challenge for #1052, part of the [language programme](https://github.com/VladimirMarko/conaled/issues/900).
The user wants authors to define new languages, models and interpretations
using ordinary mathematics, to see what assumptions justify a compilation,
and to avoid a core biased towards particular subjects.

Inspect commit `318db2b4d843ff635aedcdaa681fc31ea2c687d8` in conaled.
Paths below refer to this tree. #1050 and #1034 are separate work.
No uncommitted inputs inform this assessment.

* Read [#1052](https://github.com/VladimirMarko/conaled/issues/1052),
  `SquareKit/FirstOrderRepresentation.lean`,
  `SquareKit/FirstOrderEquations.lean`, the #1043 capability report in
  `docs/research/language-programme/capability/README.md` and relevant
  clients in `experiments/expressions/capability`. The law-free route
  and ordinary compilation remain available.
* The proposed experiment lets the author specify equations, initially
  associativity and a point with one or both unit laws. A request is
  available only at lawful models and commutes with their homomorphisms.
  Ask if this determines executable syntax. One candidate uses a free
  model of terms modulo agreement in all lawful models, then a separate
  representative selection or normalization step. Another uses normal
  forms for an explicit theory or written code with a correctness proof.
  Both their scope and their costs are open.
* Preserve the distinction between an equivalence class, some representative,
  a program choosing code uniformly and a unique normal form. Include a
  nested scoped client and a discriminating example. Do not assume all
  restrictions on models have the same effect. Keep #1046's cost question
  separate from representability.

Three independent perspectives address different risks.

1. **Models.** Check free-model construction, universes, products and
   equations, logical assumptions, and whether the proposed criterion
   gives the advertised code and composes.
2. **Author.** Trace an actual nested request through the library and
   compiler. What must authors express or prove? Compare a general
   adapter with explicit code and a normalizing provider.
3. **Limits.** Look for a genuinely different design, investigate the
   effect of finite or observational restrictions and give a separating
   test. Compare with the unrestricted theorem on the same terms.

Each assessment can use isolated scratch proofs and focused Lean invocations
with the project shell. Avoid shared builds, acceptance workspaces, tracked
edits and issue operations. State what was executed, with reproduction
details. Read the common evidence and your own scratch files only. Place
one stand-alone report per perspective in the supplied private directory
as `models.md`, `author.md` or `limits.md`. Use the corresponding
`work` subdirectory for experiments. Reports will be published alongside
this brief and a synthesis.
