# Checked numeric bitwise operations

A nominal word has all 64 bits. For a restricted interval the
[program](candidate.vive) converts to `word`, applies one bitwise
operation, then checks the result against the original domain.
The [count example](range-source.vive) takes the two low bits of the
input as the number of iterations.
Run the [word tests](../full-word/README.md) for the current replay.

## Earlier qualification

Scalar-0 admits eager `&`, `|` and `^` on the same nominal nonnegative domain.
Results keep the domain and its lower/upper checks. Logical `&&` and `||` remain
Bool-only and short-circuiting. Shifts and complement remain separate.

The independent [contract](CONTRACT.md), [Source packet](candidate.vive),
[handwritten Core](direct-core.vive) and [manual decisions](CASES.json) precede
implementation. The packet distinguishes 30 numeric histories and six original
static host/capture histories; source-only controls are counted separately.

Masks preserve actual operation constants, including constants outside their
contextual nominal interval. `Small(0..10)` can return `n & U` when the selected
result fits, whereas `n | U` fails. Intermediate failures cannot be repaired by
later cancellation. Both operands still execute once, in order, for absorbing
`0 & rhs` and `U | rhs`; their effects and traps remain observable.

Arithmetic binds before `&`, then `^`, then `|`, then comparisons. Existing count
and byte-window `..` separators keep their contextual role; no range-valued
expression, default numeric type or count/capacity expansion is introduced.

## Finite qualification

The authored Core baseline passes30 numeric/6 host Reference observations,
60 numeric native observations and12 host observations through each safe/raw
route. Candidate Surface passes60 numeric/12 host Reference observations,
120 numeric native and24 each safe/raw, with inline/shared lowering and O0/O3.
Totals are108 Reference,180 numeric native and36 host observations per route;
28 clients and144 object compilations. The six prior no-bit Core/API byte
controls remain exact. Public C result-pointer activity and Rust by-value
inactive carriers remain distinct controls.

Nine new Source methods pass. The focused numeric group passes42 methods in
both normal and optimized Python;40 existing host and77 unit methods pass in
normal Python. The Source-only count/Bytes controls preserve contextual range
endpoints. A separately informed prefix AST regression preserves unary `!`
above every binary tier. Its initial harness guessed node.value rather than
node.kind; only that assertion was corrected, with the first failure retained.
Original30/six manual expectations and runtime Sources were unchanged.

Both generated specs pass draft130/contract141,20 VC contracts,42 recovered
features,24 resource profiles,807 reviewed paths and14 grammar examples.
Runtime reports and exact producers are retained in the
[verified release](EVIDENCE-20261112.md). Qualification guards retain input HEAD
`9c8d069bf` and the exact working patch; saved inspection adds no target rerun. All172 owned outputs retired90,466,600 summed
logical bytes; allocated blocks were not measured. No Cargo/new Core build;
the roughly2GiB shared active Core Lean cache remains available.

 Existing Core and/or/xor and ordinary word/domain
guards suffice. Core source, ABI, tool JSON and reviewed source lock are unchanged.
These bounded tests cannot establish a native theorem, deployment comparison,
performance gain or the whole-agent minimum2× token-efficiency gate.
