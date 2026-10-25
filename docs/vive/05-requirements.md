# Requirements and MVP scope

IDs express goals; candidate mechanisms remain proposals until implemented and tested. Dependencies are logical prerequisites and may contain design co-dependencies; this is not a compiler import graph. Quantitative thresholds are provisional engineering hurdles to calibrate, not observed results.

| ID | Requirement / priority | Acceptance | Dependencies | Evidence trace |
| --- | --- | --- | --- | --- |
| REQ-001 | Independent correctness (P0) | All declared behavior fixtures pass without modifying the independent oracle or hiding skipped tests. | None | PRO-007, CON-008 |
| REQ-002 | Whole-task agent cost (P0) | Measure full input/output/context/repair tokens; target median <=80% of strongest baseline, with confidence intervals and no correctness regression. | REQ-001, REQ-019 | PRO-023, PRO-043, PRO-047, CON-014, CON-026 |
| REQ-003 | Agent-reliable unambiguous source (P0) | Compare familiar, compact and structured authoring on held-out tasks; count all teaching/schema/repair tokens; separate first parse/type/test success and reject ambiguity without silent repair. Human source readability is not a primary objective. | REQ-002 | PRO-039, CON-025, CON-026 |
| REQ-004 | Deterministic checking (P0) | Canonical diagnostics and checked IR hashes match across workers 1/2/4/8 and cache on/off. | REQ-018 | PRO-018, PRO-024, CON-003 |
| REQ-005 | Parallel body checking (P0) | Independent bodies can be scheduled concurrently; measure check-only wall/CPU/RSS across graph shapes; avoid small-project slowdown >10% via sequential fallback. | REQ-004, REQ-006 | PRO-009, PRO-024, CON-015 |
| REQ-006 | Correct incremental cache (P0) | Private edits reuse unaffected checks; public contract edits invalidate all semantic dependents; corrupt/stale entries fail safely. | REQ-004, REQ-020 | PRO-017, PRO-018, CON-015 |
| REQ-007 | Checked resource ownership (P0) | Reject duplicated owners, use-after-close/move, invalid states and abandoned supported paths; test file/socket/SSH/transaction/task families. | REQ-017, REQ-018 | PRO-006, PRO-029, PRO-034, CON-005 |
| REQ-008 | Fallible async cleanup (P0) | Normal/error/early/cancel/partial-init exits attempt bounded cleanup, report close failures and preserve local ownership outcomes; remote completion explicitly excluded. | REQ-007, REQ-009 | PRO-006, PRO-044, CON-005, CON-020 |
| REQ-009 | Safe bounded runtime concurrency (P0) | Reject borrowed task escape and unsafe shared mutation; bound tasks/queues and test cancellation/backpressure; no deadlock-freedom claim. | REQ-007, REQ-018 | PRO-020, PRO-030, PRO-044, CON-010, CON-022, CON-029 |
| REQ-010 | Optional runtime components (P0) | Pure kernel imports no collector, scheduler, network or reflection subsystem; full apps disclose required runtime roots. | REQ-014 | PRO-013, PRO-014, CON-031 |
| REQ-011 | Auditable interoperability (P0) | C/WIT adapters declare layouts, ownership, errors, callbacks, threads and unwind policy; malformed foreign values cannot enter safe types unchecked. | REQ-007, REQ-017 | PRO-001, PRO-019, PRO-026, CON-004, CON-019 |
| REQ-012 | First-class Wasm (P0) | Same deterministic fixtures pass native and bare Wasm; WASI 0.2/0.3 and browser host capabilities validated independently. | REQ-011, REQ-018 | PRO-032, CON-016, CON-039 |
| REQ-013 | Measured deployment reach (P1) | Publish clean-runner cross-build/setup/capability matrix and failures for every claimed target. | REQ-012, REQ-020 | PRO-031, CON-016, CON-039 |
| REQ-014 | Complete artifact accounting (P0) | Publish stripped/unstripped/transfer/full installed bytes, static/dynamic/host dependencies, features and source/tool hashes. | REQ-020 | PRO-021, PRO-040, CON-019, CON-031, CON-037 |
| REQ-015 | DefraDB equivalence and improvement (P0 ultimate) | Pinned feature-equivalent Go/Rust/candidate suites pass; target >=20% full-footprint reduction and <=5% throughput regression at matched safety. | REQ-001, REQ-007, REQ-009, REQ-011, REQ-012, REQ-014, REQ-021 | PRO-038, PRO-046, CON-034, CON-040 |
| REQ-016 | Research provenance and coverage (P0) | 100 numbered dossiers, exactly two canonical catalogues, all findings traced to sources/dispositions/requirements; gaps explicit. | None | PRO-007, CON-023 |
| REQ-017 | Explicit trust boundary (P0) | Safe code has no unchecked pointer/resource escape; unsafe/FFI contracts inventoried and independently fuzzed/reviewed. | REQ-018 | PRO-037, CON-002, CON-004, CON-042, CON-043 |
| REQ-018 | Stable static semantics (P0) | Primitive/union/generic/effect rules checked; identical overflow, bounds and evaluation semantics across profiles. | None | PRO-003, PRO-012, PRO-017, PRO-027, PRO-035, CON-006, CON-018, CON-024, CON-032 |
| REQ-019 | Agent/editor interfaces (P1) | JSON diagnostics with spans/symbols; API summaries; revision-checked edits reject stale input; context cost recorded. | REQ-004, REQ-018 | PRO-043, PRO-047, CON-026, CON-044 |
| REQ-020 | Reproducible builds and experiments (P0) | Locks, source/toolchain/host hashes and exact commands reconstruct artifacts; disclose nondeterminism and unobservable billed usage. | None | PRO-018, PRO-038, CON-003, CON-011 |
| REQ-021 | Runtime and memory evaluation (P1) | Report repeated useful-work throughput, p50/p95 startup/latency and peak memory on equivalent workloads; no empty-program-only claim. | REQ-001, REQ-014 | PRO-004, PRO-040, PRO-042, CON-036, CON-037, CON-041 |
| REQ-022 | Local readable specification (P0) | Local browser serves all dossiers/spec/matrices with search, usable navigation, light/dark, keyboard/mobile support, no remote runtime dependency. | REQ-016 | PRO-047, CON-044 |
| REQ-023 | Time to useful feedback (P1) | Measure check, emit, link, run, trace and next-edit latency independently; bounded redacted output; no release-only semantic changes. | REQ-004, REQ-006, REQ-019 | PRO-047, CON-024 |
| REQ-024 | Surface and bloat control (P1) | Every feature assigned to core/library/package/compiler/tool/UI with runtime, maintenance and context cost; deferred features are not advertised as available. | REQ-016 | PRO-039, CON-007, CON-014, CON-023 |

## Status, validation and rationale

Every row follows the brief's central objective: total cost of reaching correct, tested, maintainable software. The machine-readable requirements retain status, rationale, dependencies, evidence and validation fields. Resource, scheduler and arithmetic experiments exercise only narrow parts of these criteria. Full agent, target, proof and Defra acceptance is unrun.

## MVP non-goals

No full DefraDB rewrite, universal target support, GPU compiler, tracing GC, unbounded reflection, general macros, hot redefinition, transparent distribution, solver runtime, whole-program proof, deadlock proof, self-hosting, custom IDE, public package registry, natural-language executable syntax, or final naming/SEO. Optional packages may be researched without promising them as language features.

MVP scope: deterministic document/CRDT kernels, a static scalar/record/union frontend, declared interfaces, ownership/resource checking, C wrappers, native/Wasm kernels, compact diagnostics, tests, and a reproducible build. Async resource/runtime support requires its own acceptance gate before being included.
