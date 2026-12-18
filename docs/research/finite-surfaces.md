# One finite transition from Agda and Lean

For #1349, keep the two source languages. Share the **graph of one total
transition** when its entire domain is small enough to enumerate. Share the
proof from that graph to circuit execution. The graph cannot answer which
library name or proof the author selected.

## Contract

From either Boolean seed, read any finite word over two tagged Boolean
alphabets. Emit the state **before** each update, then append the final
state once. The empty word therefore returns one bit. In the
[original Agda client](../../experiments/existing-language-frontends/clients/AgdaClient.agda)
the left update takes the exclusive or of payload and state. The right
negates the payload. This is the actual #491 specialization of the
standard library sum eliminator. The [Lean client and compiler](../../experiments/existing-language-frontends/finite/Bridge.lean)
use ordinary sum elimination and the existing state machine runner. Neither
source supplies a case table or writes a circuit.

1. [Export](../../experiments/existing-language-frontends/finite/compare.py)
   asks the pinned Agda elaborator to normalize both projections at each of
   eight inputs. In state, tag, payload order, false and left first, the
   next bits are `01101010`. Keep the emitted bits too. A stale transition
   can have the right immediate output everywhere.
2. Generate an Agda table by constructor patterns. Check every equation by
   reduction against the imported definition in safe mode. A separate
   induction relates the client's own recursion to
   [trace](../../experiments/existing-language-frontends/finite/Agreement.agda).
   Rewriting both projections together and using congruence under cons
   proves `whole` on all finite lists. No function extensionality required.
3. Render the same rows as Lean equations. The generated agreements use
   function extensionality and constructor cases against the ordinary Lean
   programs. In `build`, a sum branch binds the payload above the input and
   saved state. A Boolean test adds a unit binder, so the inner test reads
   the payload one position out. `realizes` checks the substitution for
   **any** graph. [Source.run_correct](../../Applications/FRP/FiniteSumReactive.lean)
   then gives `transfer` for every list of accepted encodings, including
   the retained state. `flattened` recovers the Agda list convention on
   canonical inputs. Both generated circuit theorems use this law.
   The four guards execute the compiled machines.

The connecting argument identifies false, true, the two injections,
ordered pairs and list constructors literally. Each kernel checks its own
half. The cross-language identification, common rendering of the rows,
toolchains and replay driver remain trusted. A malicious generator could
present different graphs to the kernels. There is no interchange of proof
terms. The sequence runner stays in the host, and admission of arbitrary
wire data stays with the existing backend. No claim covers infinite
observations, effects, partial computation or equal resource use.

## Changes and limits

After freezing the clients and generic step and trace arguments, an
independent agent supplied [the changed Lean expression](../../experiments/existing-language-frontends/finite/Edited.lean)
and two expected traces. I specialized the
[Agda eliminator](../../experiments/existing-language-frontends/finite/Changed.agda)
to agreement on the left and disagreement on the right. Both closures now
capture the state. The type is unchanged. The next bits become `10010110`.
Both kernels reject the old graph. From false, right false alone ends at
false instead of true. I added the explicit flat-list corollary to the
bridge after the edit. The original compiler and transfer proof survived.
The initial Lean version was written with the Agda client visible.
Independence here concerns elaboration, implementation and the edit setter.

| Seed | Original | Changed |
|---|---|---|
| false | 00110 | 01110 |
| true | 11010 | 10001 |

These runs use left false, left true, right false, right true. The original
answers are from the client's diagnostic oracle. Renaming the imported
eliminator to `fold` and separately replacing the diagnostic proof by
`sym refl` preserve the whole graph. The latter changes the written
derivation and reduces to the same proof. Inspection of the source or
its dependencies is still needed to review these choices.

Agda infers the universe and type arguments of the imported eliminator
from its branches and result. Lean infers the sum parameters and uses
Boolean equality in the edit. The graph discards these choices. Agda
checked structural recursion and propositional equality with
`--safe --without-K`. The generic assertion that every self-equality proof
equals reflexivity is immediate by proof irrelevance in Lean. Agda rejects
the analogous reflexivity pattern because K is disabled. The same text
checks with `--with-K`. Neither compilation route requires that assertion.
The library also warns about indexed matches for Cubical transport. No
such computation is assumed here.

## Cost and replay

Use the repository development shell on Linux. Supply the
[Agda 2.8.0.2 archive](https://github.com/agda/agda/releases/download/v2.8.0.2/Agda-v2.8.0.2-linux.tar.xz)
and [standard library 2.3 archive](https://codeload.github.com/agda/agda-stdlib/tar.gz/refs/tags/v2.3)
in that order. The [script](../../experiments/existing-language-frontends/finite/replay.sh)
checks their hashes before extraction and uses a temporary Agda home.

```sh
bash experiments/existing-language-frontends/finite/replay.sh Agda-v2.8.0.2-linux.tar.xz v2.3.tar.gz
```

The two external archives cost 8,529,008 and 1,267,194 bytes. Agda's
dependency graphs report 42 modules each for original, alias and proof
variant and 43 for the edit including Agreement. Lean imports the existing
reactive compiler even for the independent client in this fixture. The
focused build reported 9,101 Lake jobs including dependencies. The
standalone audit covers three local Lean modules and 23 declarations.
These counts have different units. The adapter needed literal Unicode
in the interaction commands and support for qualified Boolean names.
A first negative test collided with the library's Strict module. Renaming
it and matching the elimination diagnostic fixed the test. Neither author
had to repair a mathematical proof after the change.

Each version spends 16 closed normalization queries, eight generated
Agda row proofs and eight Lean cases. The compiler duplicates eight
constant pairs under a fixed decision tree. This can grow exponentially
with input width. For #481 and #235 keep this small first-order contract
available for comparisons. [The broader proposal](existing-language-frontend-comparison.md)
in #504 still owns importing open code and its dependency closure.
The #116, #117 and #834 authoring questions include discovery and repair
that this closed export bypasses. #907's other targets would need their
own implementation laws. This result supplies no reason to impose a
common syntax or to replace direct compilation.
