# Can an author extend packet syntax without rebuilding the compiler proof?

Freeze the shared packet interface in `Examples/OpenPacket.lean` with the current repository pins. The author should be able to add an operation while retaining inspectable evidence that its selected packet is exactly what the executable computes. The question is whether this interface helps with independent changes, how much work it shifts to the author, and what laws it omits. Core semantics and syntax remain open.

A packet at index k contains an element of Fin (k+2). The host operation takes a natural expression e and gives the index and element e+1. The interface exposes a meaning in all environments, an exact typed first-order expression for both fields, and a comparison proof. The stack compiler and typed variables are frozen. Compare with implementing the change directly. Do not assume a particular library or language feature is needed.

## Trial protocol

Three authors separately investigate extension of the binding structure, extension of an introduction rule, and an alternative representation of open terms. Each receives one assignment. Keep assignments private until all initial reports have been recorded. The coordinator will choose the integration challenges before dispatch. The independent authors see no future integration source or other drafts. The common library and repository are shared prior evidence. The comparison is between changes with limited foreknowledge, not between populations of programmers.

Use only your assigned trial directory for drafts, executable probes, validation logs and a Markdown report. Do not change the checkout, imports of existing files, issues or other agents' inputs. For Lean probes use the existing development shell and `lake env lean -EhasSorry --stdin` after importing the frozen interface. For contextual LF use the pinned Beluga executable supplied separately. Keep the formal development and resource rules. If an experiment fails preserve the input and exact obstacle. Try an alternative if one is evident. Do not use admissions, overrides or new trusted code.

Report the strongest reason to retain the design, the strongest problem or limitation supported by evidence, and a minimal next test. Separate checked claims, estimates and conjectures. Record exposure, setup, authored definitions and proofs, failed attempts and checks. Use primary sources for external claims. Keep the report concise and suitable for publication, with paths relative to the repository. The coordinator will integrate the checked parts and run independent acceptance review.

The checkout is based on fed4862f82999882a9db396c7f92007b1d25ad37. The additional uncommitted interface has SHA-256 02f443b82f0cf1be5def0585433e12e5b58d9cf1caa935f2efb1c11e7495a727.
