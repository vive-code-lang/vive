# Research beyond the numbered inventory

This phase follows the 100 dossiers and the two catalogues. Supplemental work is not counted toward the article's 100 entries. Access date: 2026-10-24. Documented properties below support design hypotheses; they are not Vive measurements.

## Checked structure is useful, but not sufficient

[TypeChat](https://github.com/microsoft/TypeChat) uses type descriptions and validation to connect natural-language requests to structured results. [PICARD](https://arxiv.org/abs/2109.05093) reports constrained incremental parsing for text-to-SQL. Their transferable lesson is that a validated output boundary can exclude malformed structures. Neither result establishes lower total task cost for a new general-purpose programming language.

The proposed agent edit interface therefore validates source revision, symbol identity, operation schema, and type/effect results. It does not silently reinterpret ambiguous requests. The baseline must receive the same structured tools. Making an application contain an AI agent is a separate library problem: prompts, model calls, retrieval, and orchestration are not new core syntax.

[SWE-bench](https://www.swebench.com/) provides independent repository tasks and resolution-based evaluation. Adapt that discipline to held-out changes and regressions; do not copy its scores as evidence for this language. No agent/model comparison was executed in this project.

## Linear resources and capabilities

[Austral's specification](https://austral-lang.org/spec/spec.html) treats linear values, borrowing, module interfaces, and capabilities as explicit design concerns. This supports investigating a resource obligation distinct from ordinary affine ownership. A linear token can require a consuming transition; it cannot prove a remote peer received a close packet. Vive's proposed cleanup scope inserts a consuming operation on supported exits and reports its outcome. Its soundness, async lowering, and library contracts need separate validation.

An SSH session is not memory. A file descriptor, database transaction, lock, task, and subprocess each has a different terminal policy. An arena can reclaim storage while leaving a socket logically open; a collector can free an object without committing or rolling back a transaction. Keep cleanup contracts in types and interfaces, with implementation code responsible for protocol behavior.

## Parallel checking and invalidation

[rustc's incremental-compilation design](https://rustc-dev-guide.rust-lang.org/queries/incremental-compilation.html) describes dependency-tracked queries and change-sensitive reuse. The [parallel compiler guide](https://rustc-dev-guide.rust-lang.org/parallel-rustc.html) explicitly warns that parts of its description are outdated. Treat it as architectural evidence, not a verified current Rust speed baseline.

Proposed transfer: immutable interface records, content-addressed body queries, deterministic result reduction, and a dependency scheduler. Public inference is restricted to prevent a private body change from silently changing an exported type. Cache correctness needs compiler-version, source, imports, effect contracts, target layout, edition, and relevant flags. A cache hit is an optimization; disabling the cache must preserve semantics and diagnostics.

## Backends and bootstrap cost

[LLVM](https://llvm.org/docs/CodeGenerator.html) supplies a reusable native code-generation framework. [MLIR](https://mlir.llvm.org/docs/Rationale/Rationale/) supplies infrastructure for multiple abstraction levels and dialect lowering. [Cranelift](https://cranelift.dev/) is an embeddable backend oriented toward compilation speed and documents its supported ISAs. Backend project descriptions do not prove this frontend's latency, code size, or Wasm emission support.

Recommendation: a backend-independent checked IR; a C bridge only for isolated early experiments; LLVM as the first production-backend candidate. Reconsider Cranelift for development only after measuring the single-backend path. Cranelift compiling Wasm to native code does not make it a Wasm-output backend. MLIR is deferred until a concrete accelerator or multi-level optimization need pays for its integration cost. Do not add three backends to the MVP.

## Wasm contracts and current maturity

[WIT](https://component-model.bytecodealliance.org/design/wit.html) describes component interfaces, records, results and resources; it defines contracts, not implementation behavior. [WebAssembly security documentation](https://webassembly.org/docs/security/) distinguishes module isolation from host APIs. Isolation does not make unsafe guest memory operations valid or grant networking authority.

The [WASI roadmap](https://wasi.dev/roadmap), accessed on the date above, reports 0.3.0 and 0.3.1 shipped, native async component primitives, and support in Wasmtime 46+. It still labels 0.3.2 planned despite its October date; do not infer shipment from a schedule. Keep 0.2 and 0.3 as independently pinned capability profiles. None was executed here. A bare arithmetic Wasm module can be tested in Node without testing WASI, components, filesystem, sockets, threads, or async I/O.

## DefraDB changes the optimization question

Pinned public Go and Rust commits and source hashes are recorded in [defra-snapshots.json](data/defra-snapshots.json). The Rust source already uses checked release overflow, LTO, stripping, and size-focused optimization for some large dependencies. Its README describes separate FFI bundles and its manifest includes storage, transport, access-control, query, migration, and proof infrastructure. These are repository claims, not independently reproduced parity results.

The useful experiment is marginal: replace one verified kernel while holding all other capabilities fixed, attribute retained symbols, and measure the resulting complete artifact. Reusing the existing Rust stack may initially yield almost no size improvement. That outcome would favor a constrained Rust/tooling product over a new runtime and must remain an acceptable conclusion.

## Source verification limitations

Original CHILL and DiBOL normative rules, original S semantics, and detailed Curl implementation behavior remain limited. Modern Io source now documents WASI and browser build paths; no build was run, and historical native assumptions must not be substituted. The audit intentionally avoids precise target and performance claims for unexecuted toolchains. There is no evidence yet for universal superiority, production readiness, or lower agent cost.
