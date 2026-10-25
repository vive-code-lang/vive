# Full design coverage and conflict matrix

All 47 pros and 44 cons receive a disposition, concrete response, cost and validation. All language mechanisms remain proposed. None is marked achieved or eliminated by a production compiler. A partial disposition refers to architectural scope, not an implementation success.

| Finding | Disposition | Proposed mechanism | Requirement / decision | Cost or residual limitation | Validation |
| --- | --- | --- | --- | --- | --- |
| PRO-001 | targeted | C ABI with opaque handles and ownership annotations | REQ-011 / ADR-003 | Wrappers, ABI tests, target layouts | FFI round trips and invalid ownership tests |
| PRO-002 | targeted | Nominal records, private fields, declared interfaces | REQ-018 / ADR-003 | Interface and visibility checking | Change private layout without invalidating client checks |
| PRO-003 | targeted | Tagged unions and exhaustive match | REQ-018 / ADR-003 | Tag layout and match diagnostics | Add a variant and require all affected matches to fail |
| PRO-004 | deferred | Optional shaped-array library over spans | REQ-024 / ADR-003 | Shape rules, temporary allocation, numerical kernels | Shape-negative tests and transfer-inclusive kernel benchmarks |
| PRO-005 | targeted | Bounded task pools, channels, trace output, query budgets | REQ-018 / ADR-003 | Budget accounting and explicit exhaustion paths | Overload and resource-exhaustion fault tests |
| PRO-006 | targeted | Checked using scopes and generated cleanup ladders | REQ-007 / ADR-002 | Hidden control-flow edges must remain inspectable | Normal, early, error, partial-init and cancellation paths |
| PRO-007 | partial | Library assertions and independent contract tests initially | REQ-001 / ADR-003 | Runtime checks and specification maintenance | Mutation tests that violate a contract without weakening it |
| PRO-008 | deferred | Optional accelerator packages with typed device buffers | REQ-024 / ADR-003 | Drivers, transfer, device validation | Per-device correctness and end-to-end transfer benchmarks |
| PRO-009 | targeted | Compiler query DAG and explicit runtime task joins | REQ-006 / ADR-001 | Graph building, effects, scheduler overhead | Independent and chain graphs across core counts |
| PRO-010 | deferred | Optional solvers/rule libraries with bounded evaluation | REQ-024 / ADR-003 | Search termination and semantic teaching | Small independently solved fixtures and exhaustion tests |
| PRO-011 | partial | Ordinary typed libraries before extra grammar | REQ-024 / ADR-003 | API discovery and domain teaching | Count complete task tokens including library summaries |
| PRO-012 | targeted | Finite named effect sets on public functions | REQ-018 / ADR-003 | Effect propagation and foreign declarations | Reject undeclared I/O and unsafe effects |
| PRO-013 | partial | Opaque C handles and optional Wasm component adapters | REQ-010 / ADR-004 | Boundary validation, host footprint | Embed a deterministic kernel in a native and Wasm host |
| PRO-014 | targeted | Allocator capabilities and scoped arenas in libraries | REQ-010 / ADR-005 | Longer signatures and lifetime constraints | Fault-injected allocation failure and peak-memory tests |
| PRO-015 | partial | Validated foreign adapters rather than dynamic safe modules | REQ-011 / ADR-003 | Duplicated schemas and wrapper maintenance | Reject invalid foreign values before safe code observes them |
| PRO-016 | targeted | Immutable bindings and shared borrows by default | REQ-018 / ADR-003 | Copies or persistent-node allocation when needed | Reject mutation through shared access |
| PRO-017 | targeted | Bidirectional local inference with declared public types | REQ-006 / ADR-001 | Annotation burden at boundaries | Check bodies independently from private dependencies |
| PRO-018 | targeted | Versioned semantic interface records and content hashes | REQ-006 / ADR-001 | Public annotations and cycle handling | Private-body edit invalidation and cycle diagnostics |
| PRO-019 | targeted | C-compatible wrappers around Rust libraries | REQ-011 / ADR-003 | Rust ABI is unstable; packaging can retain large dependencies | Pinned ABI conformance and whole-footprint measurement |
| PRO-020 | targeted | Move-only task transfer and typed bounded channels | REQ-009 / ADR-002 | Copy/serialization cost and protocol design | Reject borrowed scope escape and unsafe cross-task aliases |
| PRO-021 | partial | repr(C), explicit scalar widths, backend section control | REQ-014 / ADR-005 | Portability constraints and padding | Cross-target layout fixtures and disassembly inspection |
| PRO-022 | targeted | Lexical scope with no implicit ambient imports | REQ-018 / ADR-003 | A small amount of explicit qualification | Shadowing and scope-exit negative tests |
| PRO-023 | partial | Reuse tested Rust/C packages through explicit boundaries | REQ-002 / ADR-003 | Dependency footprint, licenses, wrapper context | Dependency tasks compared against direct Rust reuse |
| PRO-024 | targeted | Parse interfaces before parallel body checking | REQ-006 / ADR-001 | Graph critical paths and cache costs | Measure check-only clean and incremental phases |
| PRO-025 | deferred | Compiler-owned derives first; sandboxed generators later | REQ-024 / ADR-003 | Expansion size, cache invalidation, source maps | Expansion budgets and generated-source diagnostics |
| PRO-026 | targeted | Constrained Rust projection as a competing prototype | REQ-011 / ADR-003 | Two source maps and semantics agreement | Same held-out tasks against direct Rust and projection |
| PRO-027 | targeted | Option[T], exhaustive matching, no implicit null | REQ-018 / ADR-003 | Some unwrap/match boilerplate | Reject use of absent values and unchecked foreign pointers |
| PRO-028 | partial | Typed iterators and structured process results | REQ-018 / ADR-003 | Schema and adapter definitions | Malformed-input and schema-change pipeline tests |
| PRO-029 | targeted | Affine ordinary values, lexical borrows, stricter resource obligations | REQ-007 / ADR-002 | Aliasing restrictions and explicit transfer | Use-after-move, alias, and lifetime compile-fail corpus |
| PRO-030 | targeted | Opt-in scoped worker pool with bounded parallel map | REQ-009 / ADR-002 | Startup, scheduling, synchronization | Useful-work scaling and small-input sequential threshold |
| PRO-031 | partial | Browser Wasm adapter and native deployment packages | REQ-013 / ADR-007 | Host capability differences and glue | Clean-machine setup and host capability conformance |
| PRO-032 | targeted | Typed ownership/effect IR lowered to native and Wasm | REQ-012 / ADR-004 | Backend implementation and semantic validation | Differential native/Wasm observable behavior |
| PRO-033 | deferred | Optional proof tools over a stable IR and contracts | REQ-024 / ADR-003 | Annotations, solver cost and trust assumptions | Disclosed assumptions and proof-regression fixtures |
| PRO-034 | targeted | Nominal typestates with consuming transition calls | REQ-007 / ADR-002 | State explosion and wrapper author obligations | SSH unauthenticated/authenticated/closed negative cases |
| PRO-035 | targeted | Functions without declared effects cannot call effectful APIs | REQ-018 / ADR-003 | Explicit capability threading | Deterministic kernel fixtures and undeclared-effect errors |
| PRO-036 | deferred | Defra query engine reused first, query IR library later | REQ-015 / ADR-003 | Large planner and semantic compatibility surface | Pinned DQL fixtures, plans and data distributions |
| PRO-037 | targeted | unsafe functions require explicit unsafe call blocks | REQ-017 / ADR-003 | Human audit, foreign contracts, trust inventory | No silent safe-to-unsafe promotion |
| PRO-038 | targeted | Nominal records plus independently specified wire codecs | REQ-015 / ADR-003 | Schema evolution and exact encoding tests | Defra IDs, float bits, canonical CBOR and migration fixtures |
| PRO-039 | targeted | One ordinary control syntax, no implicit conversions or dynamic eval | REQ-018 / ADR-003 | Some domain tasks require library calls | Language-surface budget and cold-start agent tasks |
| PRO-040 | partial | Shared generic bodies by default with opt-in measured specialization | REQ-014 / ADR-005 | Dispatch overhead versus code duplication | Symbol attribution, code-size and throughput sweeps |
| PRO-041 | targeted | Tagged state models and ordinary transition functions | REQ-018 / ADR-003 | Extra state modeling and transition fixtures | Event replay and invalid-transition tests |
| PRO-042 | targeted | Typed pull iterators with explicit failure and cancellation | REQ-021 / ADR-005 | Iterator abstraction and retained-state accounting | Large-input peak memory and partial-consumption cleanup |
| PRO-043 | partial | Versioned symbol/span edit protocol with preconditions | REQ-019 / ADR-006 | Tool schema and context-loading cost | Reject stale edits and compare payload tokens |
| PRO-044 | targeted | Join/cancel scope before resource teardown | REQ-009 / ADR-002 | Cancellation coordination and cleanup latency | Child failure, parent cancellation and escaped-borrow tests |
| PRO-045 | deferred | Library supervisors with restart budgets and idempotency contracts | REQ-009 / ADR-002 | External duplicate effects and restart storms | Crash/restart fault injection with observable external actions |
| PRO-046 | partial | Typed transaction wrappers with commit/rollback obligations | REQ-015 / ADR-003 | Lock duration and host dependence | Rollback, contention, crash-recovery and parity tests |
| PRO-047 | targeted | Fast check/run CLI, bounded traces, structured diagnostics | REQ-019 / ADR-006 | Instrumentation and context costs | Time-to-useful-feedback and whole-task tokens |
| CON-001 | deferred | Separate accelerator target and feature manifests | REQ-013 / ADR-007 | MVP has no GPU implementation | Per-device compile and behavior matrix |
| CON-002 | mitigated | Safe borrowing plus validated foreign layouts | REQ-017 / ADR-003 | Unsafe/FFI remains trusted | Aliasing and foreign-layout differential tests |
| CON-003 | mitigated | Locked inputs, clean builds, explicit capabilities | REQ-020 / ADR-003 | External service state cannot be fully captured | Clean-room source reconstruction |
| CON-004 | accepted | Small audited wrappers and runtime validation | REQ-011 / ADR-003 | Some external contracts always remain assumptions | Fault injection and boundary fuzzing |
| CON-005 | mitigated | Checked obligations plus bounded close attempts and explicit error reporting | REQ-007 / ADR-002 | Crash, abort and remote partition are outside the proof | Resource CFG and close-failure fixtures |
| CON-006 | mitigated | Explicit checked casts and uniform scalar types | REQ-018 / ADR-003 | Foreign parsing still needs validation | Conversion boundary and overflow corpus |
| CON-007 | mitigated | Small core, local inference, explicit dictionaries | REQ-024 / ADR-003 | Compiler and libraries still require teaching | Feature budget and diagnostic repair study |
| CON-008 | accepted | Independent tests and explicit proof/assumption labels | REQ-001 / ADR-003 | Intent and external truth are not fully formalized | Mutation tests and assumption review |
| CON-009 | mitigated | Unique owners and arenas; explicit shared ownership library | REQ-010 / ADR-005 | Cyclic shared graphs need weak edges or a collector package | Cycle and allocation-lifetime tests |
| CON-010 | accepted | Structured tasks, cancellation, lock-order guidance, timeouts | REQ-009 / ADR-002 | No general deadlock-freedom claim | Bounded protocol exploration and timeout tests |
| CON-011 | mitigated | Edition, compiler, target and dependency locks | REQ-020 / ADR-003 | Foreign dialect versions remain external | Pinned compatibility fixtures |
| CON-012 | inapplicable | Preserve domain-specific lessons but omit hardware/VM parity claims | REQ-024 / ADR-003 | HDL synthesis is outside MVP | Review metric definitions before comparison |
| CON-013 | mitigated | Static core and validated dynamic boundaries | REQ-018 / ADR-003 | Logical behavior still needs tests | Negative type corpus plus external-input fuzzing |
| CON-014 | accepted | Reuse native libraries and compare a constrained Rust alternative | REQ-024 / ADR-003 | Bindings and unfamiliar APIs can erase token savings | Held-out dependency tasks and footprint audit |
| CON-015 | mitigated | Declared public signatures and body-local inference | REQ-006 / ADR-001 | Private generic dependencies can still expand work | Private edit and wide graph incremental checking |
| CON-016 | mitigated | Explicit host profiles and optional runtime modules | REQ-013 / ADR-007 | OS APIs, licenses and services remain constraints | Clean-machine target/workload setup matrix |
| CON-017 | mitigated | Strict left-to-right evaluation and explicit staging | REQ-018 / ADR-003 | Library algorithms can still perform large work | Evaluation-order and expansion-budget tests |
| CON-018 | accepted | Monomorphic mutable bindings and rank-1 explicit generics | REQ-018 / ADR-003 | Some annotations remain necessary | Polymorphic-reference and recursive inference negative cases |
| CON-019 | accepted | Generated wrappers with explicit ownership/effects | REQ-011 / ADR-003 | Wrapper and host costs count in total metrics | Boundary-inclusive task and footprint measurement |
| CON-020 | mitigated | Task-bound borrows and explicit owner-task protocols | REQ-009 / ADR-002 | Async state invariants still require design | Reentrant callback and suspension tests |
| CON-021 | mitigated | Reproducible build inputs and isolated compatibility adapters | REQ-013 / ADR-007 | External platform support cannot be guaranteed forever | Migration and clean-host tests |
| CON-022 | mitigated | Bounded channels and explicit backpressure outcomes | REQ-009 / ADR-002 | Budget selection is workload-dependent | Overload and stale-reply memory tests |
| CON-023 | accepted | Experimental status, version pins, explicit acceptance gates | REQ-020 / ADR-003 | New compiler maturity will take years | Regression history, fuzzing and independent audits |
| CON-024 | mitigated | One safe semantics across dev/size/speed profiles | REQ-018 / ADR-003 | Backend bugs can still diverge | Cross-profile differential tests |
| CON-025 | mitigated | Small formal syntax and no silent semantic repair | REQ-019 / ADR-006 | New syntax still requires teaching | Adversarial parse and agent misunderstanding tasks |
| CON-026 | mitigated | Familiar ASCII syntax and canonical formatting | REQ-019 / ADR-006 | Compactness versus clarity remains empirical | Multiple tokenizer and cold-start trials |
| CON-027 | deferred | Optional proof tooling beyond ordinary checked obligations | REQ-024 / ADR-003 | No full correctness proof in MVP | Measure annotation and proof-repair effort |
| CON-028 | mitigated | Typed process arguments and no implicit eval | REQ-018 / ADR-003 | An explicitly invoked shell retains shell semantics | Adversarial argument and quoting fixtures |
| CON-029 | mitigated | Transfer/share traits and synchronized mutation interfaces | REQ-009 / ADR-002 | Unsafe code and protocol liveness remain external | Race-negative and synchronization tests |
| CON-030 | mitigated | Effects expose callbacks/awaits; prohibit reentrant access to exclusive borrows | REQ-009 / ADR-002 | Logical reentrancy still needs invariants | Adversarial callback and event-order tests |
| CON-031 | mitigated | Optional runtime components and whole-deployment accounting | REQ-014 / ADR-005 | Full database dependencies may dominate | Native/Wasm dependency and symbol attribution |
| CON-032 | mitigated | Checked arithmetic, bounds and resource semantics in every profile | REQ-018 / ADR-003 | Optimization may require proof of check elimination | Identical negative corpus across all profiles |
| CON-033 | deferred | Optional bounded solver/generator APIs | REQ-024 / ADR-003 | General search termination is not promised | Search-budget exhaustion and independent answer checks |
| CON-034 | mitigated | Explicit option/order semantics and pinned database adapters | REQ-015 / ADR-003 | Defra and foreign SQL semantics must be preserved | Adversarial query and transaction fixtures |
| CON-035 | deferred | Optional solver packages with explicit status and budgets | REQ-024 / ADR-003 | No solver in core or MVP | Known optima, infeasibility and timeout tests |
| CON-036 | mitigated | Strict evaluation, explicit iterators and bounded task state | REQ-021 / ADR-005 | Algorithmic retention still requires profiling | Peak heap and cold-start measurements |
| CON-037 | mitigated | Shared generic ABI with budgeted opt-in specialization | REQ-014 / ADR-005 | Dictionary dispatch may cost throughput | Code-size/throughput/compile-time sweeps |
| CON-038 | mitigated | Typed calls and explicit parameters | REQ-018 / ADR-003 | Backend stacks still need correct lowering | IR verifier and calling-convention tests |
| CON-039 | mitigated | Portable core with explicit target-specific adapters | REQ-013 / ADR-007 | Some features remain unavailable on some hosts | Declared target/capability matrix tests |
| CON-040 | mitigated | Separate retryable pure updates from external actions | REQ-015 / ADR-003 | Distributed exactly-once effects are not guaranteed | Retry, duplicate-delivery and recovery tests |
| CON-041 | accepted | Move transfer where valid and measured shared buffers | REQ-014 / ADR-005 | Cross-host serialization remains necessary | Transfer-inclusive latency and allocation benchmarks |
| CON-042 | mitigated | Safe checked subset and explicit audited unsafe boundary | REQ-017 / ADR-003 | Compiler and foreign code remain in trusted base | Fuzzing, sanitizer runs and negative lifetime corpus |
| CON-043 | mitigated | Sound static core plus runtime validation at foreign boundaries | REQ-017 / ADR-003 | Soundness proof and implementation validation still pending | Preservation/progress review and malformed-FFI tests |
| CON-044 | accepted | Readable text source with optional structural views | REQ-019 / ADR-006 | No visual-first authoring environment in MVP | Edit/merge task comparisons |

## Conflicts that constrain the recommendation

| Conflict | Findings | Resolution / cost | Validation |
| --- | --- | --- | --- |
| Specialization versus artifact/build size | PRO-040 / CON-037 | Shared generic bodies first; specialize measured hot paths | Matched throughput, retained symbols, compile latency |
| Resource guarantees versus annotation/cleanup latency | PRO-006/029/034 / CON-005/007/020 | Separate obligations, explicit errors and bounded cleanup; more CFG work | Agent misuse tasks and fault injection |
| Isolation versus transfer overhead | PRO-020/044 / CON-041 | Moves and bounded channels; shared buffers only under a contract | End-to-end copy and scheduling measurement |
| Platform convenience versus footprint/host dependence | PRO-031/032 / CON-016/031/039 | Explicit profiles and complete host accounting | Clean-host matrix, no hidden runtime |
| Small syntax versus ecosystem/context cost | PRO-039/043 / CON-014/026 | Reuse libraries; restricted Rust remains competitor | Cold and documented full-task agent study |
| Inference versus parallel/incremental checking | PRO-017/024 / CON-015/018 | Local inference and explicit exported contracts | Private/public edit query counts and timings |
| Rich contracts/proofs versus implementation cost | PRO-007/033 / CON-008/027 | Assertions/tests first; optional proofs with disclosed assumptions | Proof and repair cost, independent mutation tests |
| Interactive observations versus reproducibility | PRO-047 / CON-003/017 | Bounded traces over locked builds | Repeatable trace fixtures, secret-redaction review |

Potential Pareto improvements are hypotheses: removing accidental reflection roots, narrowing dependency features without losing required behavior, and fixing unnecessary copies can improve size and speed together. Removing actual capabilities is not a Pareto improvement. Machine-readable rows retain full source evidence and related/conflicting finding IDs.
