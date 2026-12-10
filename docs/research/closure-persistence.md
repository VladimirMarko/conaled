# Explicit closure persistence

The [#809](https://github.com/VladimirMarko/conaled/issues/809) consumer persists
an admitted explicit closure and reconstructs it in another process.

## Admitted values

`SquareKit.ClosurePersistence` serializes `ClosureCode.Value` and every existing
`CategoricalCompiler.Code` constructor. A `Schema` supplies rejecting base-value
and primitive codecs with exact left-inverse laws. The generic recovery theorem
does not restrict values to closed terms, compiler output, first-order captures
or selected examples.

`Examples.ClosurePersistence.schema` fixes the first consumer:

- Base values are `Nat × Bool`. Both the natural and selected Boolean tag survive.
- The only primitive is the existing independent caller's `add`, with type
  `base × base → base`.
- Types include base, unit, products, sums and arrows, with arbitrary finite
  nesting.
- The schema version is 1. It identifies the primitive table, code tags, type
  tags, base codec and byte grammar together.

The primitive codec reconstructs a member of the fixed typed primitive family.
Bytes cannot introduce a host operation or supply a trusted proof. Primitive
`Correct` and `Total` evidence remains a host-side hypothesis, discharged for the
consumer by the existing caller.

The small generic codec contract lives in `SquareKit.Codec`. The original
`Durability.Codec` structure retains its qualified constructor, projections,
implicit parameters and generated API. `Durability.Codec.toShared` and
`ofShared` are proved inverse conversions, so callers can reuse the generic
contract without losing the old interface. No durability protocol is required
for completed-file restart.

## Wire format

The archive header is the three octets `43 43 01` in hexadecimal. The remaining
payload is one tree. Tree atoms are `00 payload`; forks are `01 left right`,
with both subtrees encoded recursively. Every atom payload is one octet.
Unknown structural tags, missing payloads and trailing bytes are rejected.
There are no offsets, addresses or shared-code references.

Type trees use atoms 0 and 1 for base and unit. Products, sums and arrows use
tags 2, 3 and 4 with a pair of child type trees.

Code tags are:

| Tag | Constructor | Payload |
|---|---|---|
| 0 | identity | type |
| 1 | composition | later code, earlier code |
| 2 | terminal | domain type |
| 3, 4 | first, second projection | first type, second type |
| 5 | pairing | first code, second code |
| 6 | curry | body code |
| 7 | application | argument type, result type |
| 8, 9 | left, right injection | left type, right type |
| 10 | copair | left code, right code |
| 11 | distribution | shared type, pair of branch types |
| 12 | primitive | schema-specific primitive tree |

Except for unit, value constructors are tagged forks. Base uses tag 0 and its
base-codec tree; unit is atom 1. Pair uses tag 2 and two value trees. Left and
right injections use tags 3 and 4, carrying the other branch's type and the
selected value. Closure uses tag 5 and a pair of body-code and environment
trees. The decoder infers the environment type and checks it against the body's
domain. Composition, pairing and copair also check their shared type indices.
Transport between equal indices uses Lean equality elimination.

The concrete primitive tree is atom 0 for `add`. Other primitive trees fail
admission. A base payload is a fork of a natural tree and a Boolean atom
(0 for false, 1 for true). Natural zero is atom 0; a positive natural is a fork
whose left atom is its low binary digit and whose right subtree encodes the
quotient by two. Decoding accepts redundant leading zero digits. Encoding
always chooses the canonical spelling. Thus value recovery is exact, while
arbitrary accepted byte strings need not equal their re-encoding.

## Recovery and execution

`decodeCode_encodeCode` and `decodeValue_encodeValue` state exact recovery,
including type indices, selected code, existential captured-environment types,
capture order and recursively captured functions. `load_save` extends recovery
to actual byte lists with sufficient byte and parsing-depth limits. `codec`
packages total encoding and rejecting decoding for every value at a fixed type,
choosing finite decoding limits from the input length.

`load_save_invoke` preserves the exact result of the existing fuel-bounded
interpreter, including tags and traces. `compile_save_reload` applies the
existing `compile_simulation` under explicit primitive correctness and totality.
`invocation_sound` states the separate decoded semantic equality.

The selected example is exactly the explicit closure returned by #797's caller.
It is not equated with the independent Lean affine implementation, whose tags
may differ. The expected observations include `(28,true)` and `(46,true)`;
swapped captures produce `(22,true)` in the first case, and reversing application
and addition produces `(20,true)`. Nested and shadowing fixtures distinguish
the original scalar 7 from the shadowed scalar 9.

## Refusal and limits

The decoder reports distinct errors for unsupported version, unsupported
primitive, malformed tree/schema, truncated bytes, type mismatch, byte-bound
violation, parsing-depth refusal and trailing bytes. Tree encoding has no
reference indices to validate.

The finite parsing-depth budget bounds tree descent. The byte cap bounds the
accepted artifact size. These are distinct from the interpreter's execution
depth fuel. Execution fuel exhaustion returns `none` after successful decoding;
it is neither decode refusal nor evidence of divergence. Primitive totality
establishes eventual success with sufficient execution fuel.

## Size, work and storage

`Tree.byteSize` counts two octets per atom and one per fork.
`Tree.bytes_length` connects that model to the actual byte list.
`accounting_bytes` includes the three-octet header.

The byte encoder uses list append. Its `encodeWork` tariff counts produced
conses and copied left prefixes, so nested left-heavy trees can cost more than
their byte length. `parseWork` charges one dispatch per tree node and one
payload read per atom; it equals tree byte size in that model.

`WorkModel` and `workAccounting` add the schema-traversal stage, successful type
comparisons, the result-type check, header checks and both list-length scans.
Base and primitive codecs supply their own source-event tariffs. The concrete
example charges a fixed tariff per binary-natural level, treating natural
arithmetic as primitive operations independent of operand bit length. Checked
examples distinguish both encoding and decoding work from artifact length.
These successful-canonical-input models are not error-path work bounds,
arbitrary-precision bit-complexity results or machine-time measurements.

Environment storage reuses `ClosureCode.Value.cells`. `storedCodeCells` separately
counts all stored code constructors, including bodies inside captured closures.
Shared host objects are expanded into trees. Repeated occurrences incur repeated
encoded bytes, parsing work and reconstructed storage. No pruning or shared-code
identity is claimed.

## Process and transport boundary

Run the native adapter and its artifact tests in the pinned development shell:

```sh
direnv exec . python3 scripts/test-closure-persistence.py \
  /tmp/opencode/closure-persistence/runner \
  /tmp/opencode/closure-persistence --build
```

The evidence directory must be new. The helper builds only the focused import
closure. It copies generated dependency C into that directory, compiles with
four workers and links the runner. It records source and generated-C hashes,
dependency pins, compiler identity, executable hash, commands and process
results. Existing package outputs are read-only inputs. To rerun the tests
against that executable, omit `--build` and supply a new evidence directory.

The native producer obtains the selected caller closure from the existing
interpreter, saves the complete file and exits. A new process receives only
the file path, argument and resource budgets. It reconstructs and invokes the
closure without receiving the producer's fixture name. Tests compare full
application traces with direct invocation and check byte-identical re-saving of
the canonical producer artifacts.

Fixtures include two scalar/function captures, capture swapping, reversed
operation order, nested functions, source-compiled shadowing and equal decoded
values with different Boolean tags. Mutations of the actual saved artifact test
version, primitive, arity, type, structural, truncation and trailing-byte errors.
Byte-limit refusal, depth refusal and execution fuel exhaustion have separate
checks and diagnostics.

The format is independent of host endianness and pointer layout. Portability
requires the same schema version and primitive semantics. The external adapter
must deliver the bytes that were written; file IO and the Lean executable/runtime
are outside the pure codec theorem. No crash-atomic write, durable transaction,
authentication or persistent-storage performance claim follows from recovery.
Crash consistency remains with the durability protocols.

The IO adapter reads the file before applying decoder limits. Those limits bound
accepted decoding, not allocation by external file transport.
