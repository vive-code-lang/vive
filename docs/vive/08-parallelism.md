# Parallel checking and runtime execution

This study asked two questions. How many independent checks can a compiler schedule after a source edit? What must the runtime guarantee when a program starts concurrent tasks? The [scheduling experiment](12-results.md#synthetic-query-scheduling) measured a synthetic query graph. For the implemented compiler pipeline, see the [Core design](../../core/DESIGN.md). For runnable concurrent programs, see the [Core examples](../../core/examples/README.md).

## Compiler pipeline

```text
source + locked package graph
  -> parallel lex/parse of independent files
  -> declaration collection and interface SCC validation
  -> immutable typed module interfaces
  -> ready-queue body type/effect/resource queries
  -> deterministic diagnostic merge and checked IR verification
  -> ownership/resource lowering -> SSA
  -> backend optimization/codegen -> linker
```

Public signatures contain types, effects, generic constraints, ownership and resource contracts. Private bodies cannot influence an exported signature. Interface-only recursive groups may be checked as one SCC; recursive value initialization is rejected. Finite layout checks reject direct infinitely sized recursive records. Generic bodies check once against explicit dictionaries; concrete instantiations and optional specialization occur later and are timed separately.

Each body query reads immutable AST/interface records and writes an isolated result. Do not mutate a global inference environment from worker threads. Schedule only when inputs are available; bound workers and memory. Interned symbols use deterministic identities derived from package/module/declaration, not thread order. Collect and sort diagnostics by normalized path, byte span, code and stable symbol. Repeated compilation with different worker counts must emit identical canonical JSON.

Cache keys include compiler/IR edition, body hash, imported semantic-interface hashes, target layout, relevant flags and generated-input hashes. Cache entries are immutable, versioned and verified before use; interrupted writes commit atomically. Body-only edits can reuse callers' checks if exported contracts are unchanged. Public interface edits invalidate dependent checks transitively. Backend cache keys differ: changing optimization flags may regenerate machine code without rechecking types. Disabling caches must preserve results.

Serial bottlenecks remain: manifest resolution, interface cycles, name/layout validation, a long dependency chain, result reduction, global optimization and linking. Fine-grained tasks and serialization can cost more than they save on small edits. Begin sequentially below a calibrated work threshold. More cores do not justify more peak memory without a budget.

## Check-only measurement protocol

Generate small (1-10 modules), medium (100), and large (1,000 and 10,000) graphs with chain, wide, diamond and cyclic-interface shapes. Include generic constraints, deliberate errors, and private/public edits. For workers 1/2/4/8 up to actual hardware, record graph construction, parse, interfaces, body type checking, resource checking, cache I/O, lowering, codegen and link separately. Capture wall time, child CPU time, peak RSS, query counts, cache hits/misses and canonical diagnostic hash. Use repeated clean/cold-cache/warm-cache runs; do not hide OS page-cache conditions.

The early scheduler experiment performs deterministic synthetic signature/body checks over a dependency DAG with a process pool and content-hash cache. It measures query scheduling and invalidation, not language type-checker speed. Python process startup and serialization are visible costs. Treat a slowdown as useful evidence. Real checker scaling remains unrun until the production frontend exists.

## Runtime model

Structured scopes own child tasks and finite cancellation cleanup. Move-only capture and checked sharing separate memory ownership from task scheduling. Bounded channels return backpressure/closure outcomes. CPU parallel map uses a bounded worker pool, with a sequential path below a measured threshold. Async I/O requires a host reactor; it is not automatically CPU parallel. Foreign blocking calls require a dedicated interruptible adapter or explicitly block a worker.

Locks provide owned guards; guard transfer and suspension need explicit contracts. Actor-style owner tasks are a library option for SSH sessions and database connections. They still require bounded queues, timeout/reply state, and reentrancy-safe invariants. Atomics expose memory ordering; the compiler must not label race freedom as deadlock freedom.

Cancellation is cooperative. A runtime cannot force a non-cooperating foreign function to stop safely. Bound shutdown using driver abort contracts or process isolation. A parent cannot destroy resources while a child still holds a checked borrow. Waiting for cleanup can increase latency; this is a real cost rather than a reason to silently detach tasks.

## Execution profiles

| Profile | Planned backend policy | Unchanged semantic guarantees |
| --- | --- | --- |
| dev | Minimal optimization, incremental caching, debug info, bounded optional traces | Types, ownership, resource obligations, checked arithmetic/bounds |
| size | Reachability, section GC, shared generic bodies, LTO where justified, split symbols | Same safe semantics and cleanup behavior |
| speed | Measured inlining/specialization/vectorization and optional PGO | Same checks unless statically proven redundant |

Time to useful feedback includes instrumentation, build, startup, observation and next edit. Traces default to a fixed event/byte budget and exclude secrets/payloads unless explicitly selected. Debugging metadata, source maps and profiler symbols may be separate artifacts; record them in development footprint, not executable bytes. No runtime trace system is implemented in the arithmetic prototype.
