# What should a user trust when reusing an installed proof and program?

Assess #1057 at 52d7feba4632489091378f5154470231c6eae475.
See issue (including comments), docs/research/language-programme/frontier/README.md,
experiments/expressions/{frontier,materialize} and the adjacent source reader.
The user wants a powerful author language with small, understandable core
semantics, explicit compiler assumptions and proofs where feasible. Keep
ordinary compilation and the existing small consumer independently useful.
Choose whether, and how, joint checks should supplement those routes.
The immediate decision concerns a standalone trial on the existing paired
project. Preserve a displayed word and residual stack and the specified
author proof selections. General compilation or library adoption is open.

The coordinator has explored a provisional pilot on old #1032 data.
It found 781 records including propext and 57 records rejected for
expression metadata. A traversal stopping at unsupported names admitted
529 records and left 24 boundary names including binaryMeaning and machine
helpers. A list self-check was stopped at high memory. Kernel proofs in
pair/Links.lean, Tree.lean, Proof.lean, Client.lean and Bridge.lean use
a search tree, hit lemmas and definitional equality of two independently
quoted tables. A changed payload and harmless parameter rename both retain
the three root records. No general alignment or execution inference is
established by that observation. The pilot remains provisional and mutable
outside a frozen copy in sample/. A separate issue #1157 tracks a compiler
panic from using a logical-only declaration as executable code.

* Contract. What joint claim should be proved? Check shared queries,
  identity and remaining obligations, including which dynamic assertions
  require independent evidence. Try to break the proposed contract.
* Producer. Examine proof construction, measurement and practical checks.
  Look for unsupported cases or unsound shortcuts. What alternative would
  most improve reproducibility and cost?
* Alternatives. Seek a different mathematical presentation or smaller
  contract, test necessity on a changed client, propose decisive controls
  and identify what observation might be lost.

Work independently. No edits to checkout or common files, shared builds,
consultation with other reviewers, delegation or tracker operations.
Use read-only analysis and optional private scratch files under your
assigned subdirectory. Preserve evidence and a report.md there. Distinguish
reasoning and actual tests. State strongest objection, smallest correction,
remaining limits and what finding would change the assessment.
