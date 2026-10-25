# DefraDB as the final acceptance workload

The goal is a smaller complete deployment with equivalent features and no material performance regression. This is a future acceptance gate, not an accomplished port. Reuse of tests and FFI is valuable evidence only when the pinned suite executes against the candidate implementation and observes the same behavior.

## Baseline identity

Public commits inspected on 2026-10-24:

- Go: `a19570c8200a4e4d98fb572183157e828379cb98`.
- Rust: `53981f6b4b1b73bdcb5acfa793e49c1aeca01b14`.

[Snapshot metadata](data/defra-snapshots.json) includes source links and hashes. Local adjacent checkouts are older and were inspected read-only, not substituted. The Rust README claims Go v1.0.0-rc1 compatibility; that does not prove equivalence to the pinned Go HEAD. Establish and publish actual test compatibility before using either baseline as an oracle.

The [pinned Rust manifest](https://github.com/sourcenetwork/defradb.rs/blob/53981f6b4b1b73bdcb5acfa793e49c1aeca01b14/Cargo.toml) requires Rust 1.98 and already includes size-sensitive dependency settings, LTO, stripping and overflow checks. The initial kernel research used rustc 1.87. The [application baseline follow-up](15-defra-baselines.md) installs/selects Rust 1.98 and Go 1.26.10, builds the pinned sources, and records exact file sizes and executed checks. Source requirements and locks remain intact. Compilation and smoke tests do not establish full feature parity.

## Feature-equivalence manifest

| Area | Observable contract / fixture family | Required comparison |
| --- | --- | --- |
| Documents/schema | Types, defaults, nulls, arrays, errors, relation behavior | Exact stable outputs and errors where contractual |
| DQL/GraphQL | Queries, mutations, subscriptions, aggregates, ordering, explain, cursor behavior | Existing independent integration suites plus adversarial cases |
| Content addressing | Canonical encoding, CID/doc IDs, float parsing and bit preservation | Golden byte/ID fixtures, cross-language generation |
| CRDTs | Merge, causal history, conflict behavior, convergence | Randomized operation histories and mixed-version nodes |
| Storage/transactions | Regolith behavior, durability, rollback, scans, indexes, recovery | Crash/reopen, partial writes, low-space and large-data tests |
| Replication | libp2p, Bitswap, discovery, reconnect, encrypted transport | Go/Rust/Vive mixed-node replication and partition/heal tests |
| Authorization/identity | NAC, local Zanzibar/ACP, keys, Vera variants as selected | Deny/allow fixtures, key lifecycle and policy updates |
| Encryption/search | Searchable encryption, encrypted indexes; Rust full-text search | Equivalent feature bundle, no security reductions |
| Migrations/Lens | Wasm transformations, errors and non-destructive schema evolution | Versioned migration fixtures and failure rollback |
| APIs/embedding | CLI, HTTP, FFI header, JSON schemas, ownership and error ABI | Existing external clients and ABI stress tests |
| Additional Rust features | Optional iroh, experimental Postgres, vector/cursor/backup features as shipped | Explicitly named included/excluded feature sets, matching artifacts |
| Browser/mobile | Persistent storage, transport adapters, background/lifecycle behavior | Actual browser/device tests, not kernel-only Wasm |
| Operations | Configuration, query budgets, observability, shutdown | Load, cancellation, close-failure and recovery scenarios |

The pinned `justfile` names integration areas `basic query vector acp nac p2p encryption identity backup vera verars fts p2p_iroh cursor`. Preserve their scope. Unit tests alone cannot replace them. Its `integration-go` covers selected P2P Go tests; it is not automatically the entire Go suite. Record suite inventory, executed test IDs, skips and expected failures. A skip is not a pass.

## FFI adoption path

Begin by implementing deterministic canonical-value and CRDT kernels behind the existing C-compatible boundary. Keep allocator/free ownership, borrowed pointer validity, thread safety, callback ownership, panic/unwind policy, and error allocation explicit. Exercise boundary calls under sanitizers and malformed inputs. A wrapper may retain the existing Rust implementation for everything else, but must disclose that retained code and cannot call the result a full Vive rewrite.

Grow through query primitives, then storage/transaction ownership, then protocol/authorization modules. At each step reuse the same independently maintained fixtures; agents may not edit expected outputs to make the candidate pass. Data-format and network compatibility are hard constraints before optimization. Replaced-source inventory and foreign retained-symbol attribution make progress measurable.

## Size and performance gate

Compare at least the shipping full libp2p/Lens/Vera bundle and each selected lean or mobile bundle against the corresponding Rust bundle. The README explicitly distinguishes those capabilities. A lean artifact cannot beat a full artifact by omitting migrations or access control. Compare native CLI/library and browser/Wasm artifacts separately, and include runtimes/adapters/static dependencies and all required sidecars.

Provisional success: full contractual suite passes with no unexplained skips; at least 20% smaller complete footprint on the declared workload/target matrix; no more than 5% throughput regression and no worse p95 latency beyond an agreed noise margin at matched load; startup/memory reported independently. Calibrate the 20% hurdle against engineering cost and baseline variance before the expensive port. A 1% size difference is unlikely to justify a new language's ecosystem cost.

The [size follow-up](14-size-optimization.md) identifies Lens as a retained-code investigation, based on the pinned Wasmtime/Cranelift manifest and already shared/lazy engine. An interpreter or AOT split is an experiment, not an approved capability reduction. Test accepted new modules, host ABI, fuel and epoch/cancellation behavior, memory ceilings, concurrency limits, migration errors and rollback before selecting a replacement. External compilers and precompiled module caches count toward the bundle. No replacement engine or full-bundle measurement has run.

## Reproduction procedure and stop conditions

1. Check out exact commits into isolated benchmark directories, preserve locks, inventory features, and record toolchain/host versions.
2. Use pinned repositories' setup/doctor instructions; retain downloaded tool hashes. Build their normal optimized configurations before applying further matched tuning.
3. Inventory and execute unit, integration, FFI, Go-interoperability, migration, browser and recovery suites appropriate to each feature bundle.
4. Build the same feature bundles for the candidate, run independent fixtures, and publish all omissions, failures and skipped tests.
5. Measure complete artifacts and workloads repeatedly on declared hardware. Attribute dependency and symbol differences before claiming language-related savings.

Stop or narrow the project if retained dependencies dominate, the restricted-Rust alternative matches benefits, safety checks must be removed to win, compatibility needs a forked test oracle, or target adapters erase footprint/iteration gains. The current result is **unrun**: there is no full compiler or DefraDB port to test.
