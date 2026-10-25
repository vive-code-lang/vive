# Build plan, backlog and risks

The immediate priority is now [G0-G2 in the first-principles review](17-first-principles.md#a-falsifiable-next-implementation-plan): numeric contracts, domain-directed inference, and a held-out familiar/compact/structured authoring pilot. Complete these before freezing production syntax or numeric defaults. Re-evaluate memory, specialization and backend costs through the same measured gates. The intervals below describe larger engineering phases, not a reason to skip those experiments.

Effort ranges below are estimates for two experienced compiler/systems engineers plus part-time database/testing review. They are calendar ranges assuming sustained work, available target runners and reusable dependencies, not commitments. Staffing or required guarantees can change them substantially. Work proceeds around uncertainties before a broad implementation.

## Stage 0: research and isolated feasibility

Estimated 2-6 engineer-weeks for deeper independent review and repeatable pilots beyond the artifacts delivered here. Deliverables: complete inventory/dossiers/catalogues, provisional requirements/spec, three alternatives, resource/size/scheduler experiments, local documentation. Critical path: source gaps, syntax/agent pilot, cleanup semantics review. Source verification, browser QA and independent fixture design can run concurrently. Exit: all 100 entries accounted for, every finding disposed, no unsupported performance claims; decide whether B merits more work than A. Current delivery covers these research artifacts with explicit unrun validations.

## Stage 1: narrow proof of concept

Estimated 6-12 weeks with two engineers. Implement a Rust frontend for scalar/record/union kernels, declared interfaces, a checked IR verifier, local inference, deterministic diagnostics, and synchronous resource obligations. Reuse one backend; keep the C bridge for differential testing. Extract a canonical encoder/CRDT kernel behind the existing Defra C boundary. Dependencies: stable wire fixtures and resource rules. Critical path: trusted IR and obligation analysis. In parallel: baseline tooling, API summaries, native/Wasm harness and fuzzing. Exit: independent native/Wasm kernel fixtures, compile-fail resource corpus, clear pass/fail agent pilot and full retained-dependency accounting.

## Stage 2: MVP developer toolchain

Estimated 3-6 additional months. Add module query caching/parallel body checking, constrained generics, source mapping, allocator/arena interfaces, compact diagnostics, canonical formatting, package locks, bounded task/channel runtime, and async cleanup only after its own proof/test review. Add files/sockets/transactions before a real SSH wrapper, then validate all lifecycle failure paths. Critical path: async borrowing/cancellation and FFI contracts. Backend work, editor/LSP integration, resource packages and CI target adapters can run in parallel after interfaces settle. Exit: reproducible builds, held-out task study, representative kernel size/throughput results, cross-profile semantics, supported target manifest and no silent unsupported features.

## Stage 3: experimental developer release

Estimated 6-12 additional months. Harden incremental cache correctness, crash-safe tools, package migration, debug/profiling output, sanitizers, fuzzing, loader/host isolation, stable ABI wrappers, docs and compatibility policy. Independently port larger query/storage slices where evidence supports doing so. Critical path: ecosystem reuse without footprint or token regressions. Portability runners, standard-library work, database integration and diagnostics studies can proceed in parallel. Exit: externally reproducible results, versioned issue/limitation list, multiple real projects, held-out maintenance tasks and no safety regression across profiles.

## Stage 4: production-readiness and ultimate Defra gate

Estimated 12-24+ additional months with broader library/platform support; may require more staffing. Scope: independently reviewed checker/runtime, sustained fuzzing, security response, release/signing/update process, supply-chain and licensing review, long-run recovery/load tests, real SSH/FFI audits, browser/mobile runners, complete feature-equivalent Defra suites and deployment measurements. Critical path: full behavior parity and operational maturity. Do not infer production readiness from a compiler version number. Exit: documented supported matrix, stable semantics/ABI migration, no unresolved critical safety defects, and independently reproduced acceptance results. Full Defra port duration is separately uncertain and can exceed this range.

## Prioritized backlog

| ID | Work / dependencies | Acceptance | Priority |
| --- | --- | --- | --- |
| B001 | Close CHILL/DiBOL/S/Curl evidence gaps | Normative or explicitly bounded evidence; revise findings if needed | P0 research |
| B002 | Independent review of resource and async borrow rules | Concrete counterexamples resolved; no affine/linear conflation | P0 |
| B003 | Restricted Rust versus new-syntax pilot | Whole-task context/repair costs, independent tests, pinned models | P0 |
| B004 | Stable typed IR and negative corpus | Verifier rejects malformed types, effects, owner paths and layouts | P0 |
| B005 | Canonical Defra value/CRDT fixtures | Same bytes, float bits, IDs and merge results across pins | P0 |
| B006 | Real body query engine | Deterministic errors; private/public edit invalidation; actual scaling | P0 after B004 |
| B007 | Async cleanup lowering and safe FFI wrappers | Partial-init, error, timeout, cancellation and unwind-policy cases | P0 after B002/B004 |
| B008 | Native/Wasm target adapters | Actual capability tests and complete footprint | P1 after B004 |
| B009 | Shared generics versus specialization | Pareto report on compile time, bytes, memory and throughput | P1 |
| B010 | Agent edit/API/diagnostic tooling | Revision-safe edits and measured schema/context costs | P1 after B003/B004 |
| B011 | Defra feature-equivalent bundles | Independent pinned suites, no skipped-capability size victory | Ultimate after B005-B009 |
| B012 | Debug, profiler and release hardening | Source-level failures, split symbols, reproducible signed artifacts | P1 before release |
| B013 | Retained-symbol attribution for pinned full Defra CLI/FFI | Runtime/compiler/codecs/crypto roots and complete bundle bytes with features preserved | P0 size |
| B014 | Lens execution strategy behind parity harness; depends on B013 | New modules, host calls, sandbox/cancellation/fuel/memory/concurrency outcomes preserved; full footprint and throughput measured | P1 after attribution |
| B015 | Descriptor-shared ordinary destruction and sort bodies; depends on B004/B013 | Preserve layouts, initialized flags, destruction/comparison/unwind semantics; include dictionaries; compare bytes and useful-work throughput against tuned Rust | P1 measured priority |
| B016 | Domain-directed numeric inference; depends on numeric boundary/overflow oracle | Infer local domains/layouts without target-dependent semantics or hidden bigint roots; compare fixed-width and exact controls; measure repair and compile costs | P0 before type freeze |
| B017 | Familiar/compact/structured agent pilot; extends B003/B010 | Paired held-out tasks, all context/schema/repair tokens and decoder overhead, separate parse/type/test success; no assumed human-readability objective | P0 before syntax freeze |

B009 now has a [controlled backend feasibility result](14-size-optimization.md): shared bodies and two hot specializations avoid most 64-layout code growth, and 192 solver lemmas justify specific redundant index-check removal. A typed generic implementation, non-affine dictionaries, automatic byte budgets, proof invalidation, production profiles and memory/startup measurements remain open. B013 now has actual pinned default CLI builds and retained-symbol attribution; full CLI/FFI capability bundles and installed footprint remain open. The [application follow-up](15-defra-baselines.md) finds 10.3 MB in repeated generic families and zero savings from conservative ICF, which prioritizes B015. B014 engine replacements remain unrun. An explicit Int64 wrapping-add operand primitive passes scalar controls and an added native FFI comparison with pinned stored-document code; it is not a shipping-path or full CRDT replacement.

## Risk register and assumptions

| Risk | Likelihood / impact (judgment) | Mitigation / falsifier |
| --- | --- | --- |
| New syntax increases agent total cost | High / high | B003; choose A/tooling if gains disappear |
| Cleanup obligations become complex or unsound | High / critical | B002/B004/B007; narrow supported async/resource forms |
| Retained database dependencies dominate size | High / high | Symbol attribution; stop broad rewrite if no material marginal benefit |
| Shared generics lose too much throughput | Medium / high | Measure and selectively specialize within a code-size budget |
| Parallel checking overhead hurts edits | High / medium | Sequential threshold, immutable local queries, measured invalidation |
| Platform/host differences defeat deployment claims | High / high | Narrow explicit matrix; disclose adapters and unsupported capabilities |
| FFI erases safety guarantees | High / critical | Audited small boundaries, fault injection, sanitizers and unsafe inventory |
| Test oracle tracks a stale Defra snapshot | Medium / high | Pin both source versions and executed test inventory |
| Ecosystem/tooling effort exceeds language benefit | High / high | Maintain A; compare end-to-end work rather than syntax tokens |
| Formal-looking spec creates false confidence | Medium / high | Separate proposed/documented/measured and publish counterexamples |

Assumptions: fixtures can be reused under their licenses; maintainers can identify intended compatibility; no missing CoLang implementation exists in this workspace; production work can obtain required SDKs/toolchains; agent experiments can access observable usage data. These assumptions are not verified facts.

## Stop, simplify or redirect

Choose restricted Rust if it matches safety/editing benefits at lower total cost. Narrow to a compiler/tooling layer if libraries dominate language value. Defer async if its cancellation/borrow rules are not auditable. Stop performance claims if safety or capabilities must be weakened to obtain them. Revisit a VM only for workloads whose host convenience pays for its full runtime. Do not self-host, add a registry or design a GPU language before the focused workload validates the premise.

Open questions: exact borrow expressiveness versus diagnostics; representation-shared generic ABI; fallible close retry-token ergonomics; semantics of cleanup-error aggregation during cancellation; session lease sharing; source/IR edit protocol stability; and which full Defra bundles can plausibly shrink. Each has a linked backlog experiment; none is silently treated as settled.
