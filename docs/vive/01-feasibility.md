# Phase 1: feasibility and project inventory

Status: research baseline, 2026-10-24. The language name is Vive, confirmed on 2026-10-25. Market claims remain unvalidated.

## Inventory

The initial workspace contains only `prompt/1_Intro.txt` (186 lines). There is no CoLang source, compiler, test suite, dependency manifest, Git metadata, or existing site to reuse. The prompt is preserved unchanged. New documentation follows `docs/vive/`. No existing implementation was renamed.

The original brief now lives at [docs/project-brief.txt](../project-brief.txt);
the paragraph above describes the initial workspace, not the current tree.

Read-only inspection found adjacent DefraDB checkouts. The local Rust checkout at `../source/rustradb` is commit `571980792e8c936335ae97ff6bba879f6325c7b0`; the local Go checkout is `c337529f68afa65de207dddf4f687b647844bfa6`. The local Rust README describes about 85% completion and redb storage. The public default branch describes Regolith and fuller parity. These are different snapshots; neither is a verified current parity baseline. Public commit pins and feature manifests must govern the final comparison. The local Rust release profile already enables LTO, one codegen unit, and stripping: weak default Rust builds are an inappropriate opponent.

Available tools include Python 3.12.7, rustc 1.87.0, Clang 18.1.8, Node, and Go. Browser automation packages and cached engines are present outside this workspace. Their availability does not establish target support or benchmark results.

## Highest-risk assumptions

1. A new syntax can improve total agent task cost after teaching, retrieval, and repair. This is a hypothesis; model familiarity can favor Rust or TypeScript despite more source tokens.
2. An affine resource system plus checked cleanup can be simpler than Rust while retaining useful guarantees. At-most-once ownership alone does not require cleanup. Async close introduces cancellation and failure states.
3. A smaller runtime can materially reduce a database binary. Storage, crypto, TLS, query engines, networking, compression, and retained foreign libraries may dominate language overhead.
4. Explicit module interfaces can make independent checking parallel. Graph shape, cache cost, generic instantiation, and small-project overhead limit speedup.
5. Native and Wasm can share semantics. Browser capabilities, WASI hosts, networking, threading, and durable storage still require adapters.

## People and first workload

People directing agents need behavior-level tests, reproducible runs, honest capability labels, and clear failure explanations. Agents need stable symbols, local types, compact structured diagnostics, canonical edits, and dependency summaries. Engineers need readable source, ABI contracts, traces, debuggers, an unsafe boundary inventory, and operational controls.

Start with deterministic document transformations, canonical encoding, hashing adapters, and CRDT merge kernels extracted from pinned DefraDB behavior. This is narrow enough to establish output equivalence, native/Wasm behavior, and artifact accounting before implementing storage or P2P. CLI tools and data processing follow. General services depend on networking and structured concurrency. AI tensor kernels and application-agent frameworks are separate optional libraries, not reasons to enlarge the core.

## Three competing premises

| Option | Plausible benefit | Main cost | Falsification experiment |
| --- | --- | --- | --- |
| New language with typed IR | Unified resource, effect, and edit rules | Compiler, libraries, teaching, unfamiliarity | Same held-out tasks with total documentation and repair tokens counted |
| Restricted Rust dialect / source projection | Reuse crates, native/Wasm backend, established tooling | Rust semantics remain; translation diagnostics need mapping | Compare generated Rust plus a resource lint against new syntax |
| Rust with better agent tooling | Familiar source and full ecosystem | Cannot easily change type semantics | Same API summaries, diagnostic envelopes, test harness, and budgets |

A readable projection over a typed IR is worth prototyping, but serialized IR must never become the only auditable source. Stable symbol IDs should survive formatting. Machine edits must validate against a source revision and reject stale preconditions.

## Provisional requirements and alternatives

Confirmed goals: tested correctness, safe resource ownership, independently checkable modules, bounded runtime concurrency, first-class Wasm, transparent binary accounting, readable local docs, and DefraDB parity as the eventual acceptance workload. Candidate mechanisms are not requirements: local inference, explicit effects, arenas, checked cleanup scopes, LLVM, Rust implementation, and C ABI are alternatives pending the audit.

Compare memory strategies on cyclic graphs, transaction lifetimes, task transfer, FFI, deterministic disposal, latency, and diagnostic burden. Compare native AOT, bytecode, Wasm, and transpilation on actual deployment footprint including runtimes. Retain a constrained-Rust path if benefits do not justify a new compiler.

## Evaluation before commitment

Measure first parse, first type check, first independent test success, eventual success, and regressions separately. Use held-out construction, change, debugging, dependency, concurrency, and resource tasks. Track total tokens, context and output, tool calls, elapsed time, cache state, and observable billed costs. Do not infer token counts from characters. Measure native and Wasm size, dependencies, startup, memory, and useful-work throughput separately from compile latency.

Provisional gates: no independent correctness regression; median total task tokens at most 80% of the best baseline with uncertainty reported; at least 20% smaller complete deployment footprint for selected equivalent workloads; no more than 5% throughput loss at matched safety; no release-only arithmetic semantics. These are engineering targets for calibration, not measured improvements. A full database can fail them even if kernels pass.

## Initial build outline

Complete the numbered source inventory, substantive dossiers, and consolidated findings first. Then compare architectures and make reversible decisions. Only isolated prototypes follow: resource obligations with controlled faults, dependency-aware checking, familiar syntax parsing, and native/Wasm size. Production implementation waits on those results and independent review. Do not start by porting a complete database.

Evidence for source-specific technical findings is attached in the subsequent audit and bibliography. No new-language performance or parity result exists at this stage.
