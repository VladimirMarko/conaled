# Optional set deletion recovery

Issue #588 recovers the set interface and clients from
`Applications/Collections/Set.lean` and the set portion of
`Examples/SetMapContracts.lean` at local donor commit
`20a5b5537a704be016d09e4eb31db0dad8a12d61`.

## Interface and checked clients

`Applications/Search/AbstractSet.lean` retains the insertion-only interface.
Its `Laws` supplies empty meaning/validity, insertion meaning/validity, and
Boolean membership reflection. `AbstractSet/Deletion.lean` adds optional
`DeleteOps` and `DeleteLaws`, supplying deletion meaning/validity. These are
the donor's seven obligations. The current pointwise `add` and `remove`
present singleton union and singleton difference, respectively.

The observer remains a mathematical `Set α` (a membership predicate).
`AbstractSet/Boolean.lean` implements deletion for supplied Boolean functions
using `DecidableEq α`; it does not construct executable membership for every
mathematical set. Arbitrary Boolean functions are allowed, including functions
with infinite support.

`AbstractSet/DeletionClient.lean` defines insert/insert/delete as a mixed update
word. Its meaning retains the initial set:

```text
member q (client a b s) = true ↔ q ≠ a ∧ (q = b ∨ observe s q)
```

Validity and meaning follow from the existing arbitrary-word executor.
Cross-realization agreement requires valid initial states with equal
observations, but no operational refinement between those states. Plain query
agreement belongs to insertion-only `Laws`; mixed-word and client agreement
use `DeleteLaws`. Element and both carrier universes remain independent.
Only `clientSquare`, like the existing `representation`, `insertSquare` and
`deleteSquare`, specializes to a common universe.

The metadata realization pairs a Boolean function with an even natural counter.
Every mutation adds two. Projection is an operational refinement and transports
the function model's laws to the pair. Counter parity is a validity condition;
rejecting an odd counter does not assert that its membership answers are wrong.
The counter records mutation history, not execution cost.

`Examples/AbstractSetDeletion.lean`, imported by `SquareApplications`, checks:

- arbitrary valid paired starts, client meaning/validity, and function agreement;
- repeated keys, a distinct surviving second key, and an initially present
  third key unaffected by the client;
- absent deletion after the client, with equal whole-set observations but a
  changed state and counter (six to eight);
- unequal valid states with counters zero and two, equal observations and
  agreeing client queries, plus the odd-invalid control;
- initialization, including an empty key type, primitive relational mutation
  schemas and membership reflection, and the composed client square;
- existing ordered-tree deletion against a matching Boolean function;
- mixed-word comparison between a Type 1 tree carrier and a Type Boolean
  function carrier over Nat keys.

## Coverage limits

This recovery uses the existing implemented ordered-tree deletion laws; abstract
laws alone do not deliver full BST or interval-list algorithms. It does not
recover the donor file's map/association-list clients. C06-035's full
set/partial-Boolean-map embedding and normalization remain unestablished here.
In particular, an absence-versus-stored-false example would only distinguish two
map states with the same some-true observation, not prove that full result.
Historical INT/XA01 identifiers in the ledger are provenance, not live issues.

## Source and licence

The donor's `docs/research/fdsa-adt-refinement.md` identifies *Functional Data
Structures and Algorithms*, Chapter 6, by Tobias Nipkow, printed pp. 77–83
(official July 27, 2026 PDF, SHA-256
`9633e91729287dff6cff7c390546d8354b3f3d292fed3eb4cad2b66c891d1645`).
Its Isabelle interface source is pinned to commit
`f86f290225eebcc52c1ae7dba2e098f405f51c21`, `Set_Specs.thy`, SHA-256
`601f6ff60e58de9d0c608b3b40ddf9105f9eb9fbeb7caabfeb9efc038d0d99d0`.
The donor records this BSD-3-Clause notice for the adapted interface:

```text
ISABELLE COPYRIGHT NOTICE, LICENCE AND DISCLAIMER.

Copyright (c) 1986-2026,
  University of Cambridge,
  Technische Universitaet Muenchen,
  and contributors.

  All rights reserved.

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions are
met:

* Redistributions of source code must retain the above copyright
notice, this list of conditions and the following disclaimer.

* Redistributions in binary form must reproduce the above copyright
notice, this list of conditions and the following disclaimer in the
documentation and/or other materials provided with the distribution.

* Neither the name of the University of Cambridge or the Technische
Universitaet Muenchen nor the names of their contributors may be used
to endorse or promote products derived from this software without
specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS
IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED
TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A
PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
(INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
```
