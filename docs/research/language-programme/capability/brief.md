# Can an author require a missing operation?

Assess #1043 at 021129c275292717b71ac6813ce83ea4b41a8193. See issue
in the task record, experiments/expressions/law/Separation.lean,
docs/research/language-programme/law/README.md, the family trial,
Examples/AssignmentLibrary.lean, ScopeLibrary.lean, ExpressionLibrary.lean,
FiniteTheory.lean and the first-order interpretation and stack facilities.
Ignore uncommitted #1042 changes. The user values expressive library-defined
meanings, independent ordinary compilation and a small general core.

A candidate design treats a missing constant as a requirement on the
allowed interpretations of a vocabulary. Supply typed images for operations
and explicit evidence for the laws the client uses. Compare a distinguished
generator with a new nullary operation and a restriction on admissible
assignments. The binary target cannot produce an empty word from arbitrary
nonempty inputs. This obstruction does not by itself select an extension.
Retain direct clients and arbitrary remaining runtime inputs and saved tails.
Preserve which definition and proof the author chose. No particular reader
extension, primitive or migration is presumed.

* Semantics. What is the weakest contract, which implications hold, and
  which are strict? Find a discriminating mathematical client, including
  reuse or failure of eliminability with no unit laws.
* Author. How could ordinary forms express and discharge a requirement?
  Explore reuse and a second extension, cost to the caller and proof
  fidelity. Identify any irreducible host step in a concrete trial.
* Compiler. Compare ways to provide or reject an operation through existing
  machinery. Check semantic and operational obligations through scoped
  recovery and the stack for an actual client, and the limits of that design.

These lenses separate what is required, who can express it and whether
an implementation meets it. Record each assessment independently with
its evidence and limitations.
