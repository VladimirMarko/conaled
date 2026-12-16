# Moving identity proofs between two surfaces

Keep both file formats for a next trial on transport. The
[Agda-like file](../../../experiments/expressions/dialects/Corpus.alike)
retains the reflexivity clause, while
[slean](../../../experiments/expressions/dialects/Corpus.slean) makes
elimination explicit. Both produce the same six declarations. Each
agrees by reduction with an independently written
[Lean client](../../../experiments/expressions/dialects/Ordinary.lean)
of the embedded calculus. Reversing two loops passes type checking
and fails that comparison.

This is a conditional success for the proof bodies. The header records
universe roles without deriving universe polymorphism. On the
[superficial translation criterion](../agda-core-and-slean-frontends.md#superficial-translation-into-slean)
the trial falls short of translating the whole source modules. In
particular the second reflexivity match in η remains outstanding.
Neither file is input to a stock Lean or Agda compiler.

## Corpus and edits

The source snapshot is [ba9baba4](https://github.com/VladimirMarko/conaled/tree/ba9baba4f295ead2b9aa30ca96a4669b1fa07b19).
[IdentityPattern](../../../experiments/agda-internal-retention/IdentityPattern.agda)
supplies identity and based elimination.
[FrozenMemo](../../../experiments/dependent-higher-identity/FrozenMemo.agda)
supplies computation and nested transport. The latter imports cubical
library inductive equality. Both use intensional identity here.
Treating the two imported eliminators as the same rule at this interface
is a requirement on an interpretation. We have no theorem identifying
their Agda implementations.

| Source | Adaptation in both | Additional slean edit | Outcome |
|---|---|---|---|
| Module headers | Move generalizable levels, carrier and module family to a common header. Rename ℓ to a. Explicitly supply a role for the second level even when unused. Select identity, reflexivity and transport by fragment. | Write Type for Set and mark parameters implicit. | Module adaptation and qualification. Level checking remains external. |
| identity | Bind the input by name. | Replace the equation by a definition. | Binding and notation only on a supplied carrier. |
| J | Name the root datum d. The endpoint and path vary together. | Replace the final refl pattern by cases on the path and return d. | Same eliminator and motive. The endpoint and path are bound inside the extended context. |
| j-beta | Rename to jBeta. Keep the call to J, same motive and datum. | Write prefix Id with parentheses around the call. | Notation and qualification. Requires judgmental root computation. |
| Memo.v | Lift B out of Memo and name both paths and input. | Replace arrows between binders by juxtaposition. | Binding and module adaptation. Same two transports in order. |
| again and loop | New controls. Call v under a third transport, then separately test two endoloops. | Same binder changes. | Earlier calls infer endpoints from supplied paths. No new mathematics. |

Across the files, explicit parameters retain order. Braces indicate
inferred endpoints. A colon and arrow in a motive describe a family in
context, with no extra object function type assumed. The pinned source
retains the imports, options, unused declarations and module structure.
The two files record just this selection.

## What the files mean

[The translator](../../../experiments/expressions/dialects/surface.py)
accepts one declaration per line in slean or a signature and a clause
on consecutive lines in the Agda-like notation. It recognizes fixed
headers, a point identity, the based eliminator and its computation,
and maps between fibers. These maps accept implicit points, paths
between them and one element in a source fiber. A body can use the
element, transport a subexpression or call an earlier map on paths
and a subexpression. A call determines each implicit point from its
path endpoints and input. Ambiguous, absent or inconsistent instances
fail. For example, adding an unused implicit point to v leaves the
call in again without a way to determine that point. Remove it or
supply evidence determining it. There is no recursive search. The log retains
declaration labels. To recover local names such as p, q and u, read
the corresponding source telescope. The log and generated Lean use
positional arguments and earlier calls such as decl3.

The receiving interface is
[Reference.Derives](../../../SquareKit/Internal/DependentJudgments/ReferenceCalculus.lean)
over an arbitrary declaration list Ξ. Its terms record derivations in
Type. Every declaration is a schema over open expressions and whatever
typed premises its arguments need. For example, B needs a type judgment
in the context Γ extended by A. A value in B at x needs a term judgment
for substitution along the section of x. The reference
[path rules](../../../SquareKit/Internal/DependentJudgments/ReferencePath.lean)
derive transport with these exact endpoints.

* For J the motive lives over the varying endpoint and its path from
  the base point. The root datum inhabits its specialization at the
  reflexive path. Elimination returns a term in the extended context.
  There are no extra point and path parameters to this construction.
* At the root, the selected J term can be substituted. Its typed
  computation equation identifies the result with d. The
  [conversion adapter](../../../experiments/expressions/dialects/Root.lean)
  uses congruence of the identity type and conversion to type the
  reflexivity term at that identity. This step would need replacement
  if the setting supplied only propositional computation.
* The two transports in v compose at y. The result of the call to v
  in again supplies the input at z. The file checker detects an
  endpoint mismatch before emission. The loop example instead has
  both paths at x, so that test cannot distinguish their order.

The header names a carrier level and a family level. The output takes
typed expressions as parameters and makes no claim about codes, level
constraints, resizing, cumulativity or a type of all types. No modal
structure or crisp variables enter. The proofs are syntactic. Use
in a model still needs an interpretation of these declarations,
including substitution, the chosen identity rules and conversion.
There is no automatic change to the model or its equality. Other
fragments can target different interfaces. This trial only shares
the six derivations between two readers.

## Failure boundaries

[Negative inputs](../../../experiments/expressions/dialects/test_surface.py)
also exercise three proposals as extensions of the Agda-like file.

* [η](../../../experiments/expressions/dialects/eta.part) needs
  composition, a second match and the correctly specialized motive
  after the first match. The expected target mentions v. A proof
  with the other orientation or a pre-installed η law would change
  the work done by the caller.
* [W](../../../experiments/expressions/dialects/w.part) needs a dependent
  sum whose second component mentions transport, as well as composition.
  Checking the pairing w needs W formation, v and η. Separately,
  apd-η uses the family K q u, the path h between paths, η and apd.
  It has no dependency on W or w. Both extensions remain open.
* [The fixed loop](../../../experiments/expressions/dialects/k.part)
  asks to prove every loop reflexive. Matching as though the endpoint
  could vary would silently add a principle. The reader refuses this
  case. An explicit assumption or a restriction of the setting would
  change the contract. This is a test of admission, with no claim
  that the ambient calculus proves independence of that principle.

These files are diagnosed at their first unsupported operation.
The reader does not validate the rest of an unsupported declaration.
A rejection by the reader establishes no mathematical impossibility.

### Corresponding slean proposals

These sketches are on paper only. Line breaks show the proposed scopes.
The executable tests above diagnose the Agda-like inputs.

```text
def eta {x y z : A} (p : Id x y) (q : Id y z) (u : B x) :
    Id (v p q u) (transport B (p ∙ q) u) := by
  cases p
  cases q
  exact refl

def W {x y z : A} (p : Id x y) (q : Id y z) (u : B x) : Type b :=
  Sigma (B z) (fun value => Id value (transport B (p ∙ q) u))
```

In both proposals eta renames η. Both keep p before q in composition,
reuse v in the same orientation and require the original judgmental
reductions at reflexivity. The two slean cases spell out the clause
patterns. The first must specialize the remaining telescope, including
the source of q. For W both files name the two paths and the fiber
element. The slean body refers to z bound in the header where the
clause explicitly brings z into scope. Id, Type, Sigma and fun are
notation changes from the Agda-like file. Composition and dependent
elimination for eta, and composition and dependent sum formation for W,
are requirements on the selected rules. No new mathematical premise
is offered to bypass either missing elaboration.

## Replay and caller effort

Run in the [development environment](../../../README.md#development-environment)
from the repository root.

```sh
lake build SquareKit.Internal.DependentJudgments.ReferencePath
bash experiments/expressions/dialects/replay.sh
```

The [driver](../../../experiments/expressions/dialects/replay.sh)
checks generated bytes and the two earlier calls, then checks
[agreement](../../../experiments/expressions/dialects/Compare.lean)
by reflexivity of the six derivation functions. This last check
uses Lean equality **about** derivations. The identity types **in**
the example are object expressions. Reversing the last two path
arguments inside the body of loop still compiles, but the original
comparison by reduction fails. An inlined call could reduce to the
same derivation. That is why the replay also checks the emitted calls.
These checks cover the chosen files. They leave the reader trusted
on arbitrary input. The bounded elaboration contract in #147 separates
source fidelity from target typing on a different fragment. A comparable
proof for these two readers remains open.

| Input | Bytes including headers | Work at the call to v inside again |
|---|---:|---|
| Ordinary embedded Lean | 1955 | Family, three points, two paths and input with typed premises |
| Agda-like | 714 | Two paths and input |
| slean | 590 | Two paths and input |
| Generated Lean | 2205 | All seven arguments restored |

Ordinary Lean and generated Lean share the 1357-byte adapter. The two
short files also rely on the shared 222-line reader (9977 bytes). This
counts maintained source separately from the individual declarations.
Header and whitespace
choices affect the byte totals. The ordinary client deliberately writes
the judgments in full. A Lean library could abstract those as well.
No agent, speed or familiarity ranking follows.

For #117 use the family-map subset, including earlier calls and
same-endpoint loops. Ask for a new application and a change to the
order under a fixed endpoint, check both the resulting expression and
the intended dependency, and compare visible premises with and without
a library wrapper. Keep proof discovery separate from the comparison
of notation. The choice between inferred and explicit levels, a
general dependent pattern compiler and a module system remains open.
