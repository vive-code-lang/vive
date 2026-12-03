# DefraDB as the final acceptance workload

The original acceptance plan asked whether Vive could reduce installed size while preserving database behavior and throughput. The baseline pins below identify the engines used to define equivalent features. For the components that run through DefraDB's callers, see the [port guide](https://github.com/vive-code-lang/defradb). For the stock-engine comparison developed from the workflow below, use the [indexed reopen protocol](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/tests/upstream/INDEXED-REOPEN.md).

## Baseline identity

Public commits inspected on 2026-10-24:

- Go: `a19570c8200a4e4d98fb572183157e828379cb98`.
- Rust: `53981f6b4b1b73bdcb5acfa793e49c1aeca01b14`.

[Snapshot metadata](data/defra-snapshots.json) includes source links and hashes. Local adjacent checkouts are older and were inspected read-only, not substituted. The Rust README claims Go v1.0.0-rc1 compatibility; that does not prove equivalence to the pinned Go HEAD. Establish and publish actual test compatibility before using either baseline as an oracle.

The [pinned Rust manifest](https://github.com/sourcenetwork/defradb.rs/blob/53981f6b4b1b73bdcb5acfa793e49c1aeca01b14/Cargo.toml) requires Rust 1.98 and already includes size-sensitive dependency settings, LTO, stripping and overflow checks. The initial kernel research used rustc 1.87. The [application baseline follow-up](15-defra-baselines.md) installs/selects Rust 1.98 and Go 1.26.10, builds the pinned sources, and records exact file sizes and executed checks. Source requirements and locks remain intact. Compilation and smoke tests do not establish full feature parity.

## Proposed first workflow for #25

Use the existing [write and reopen history](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/tests/upstream/storage_reopen.py)
as the starting corpus for [the joint oracle decision](https://github.com/vive-code-lang/vive/issues/25).
It creates `Entries { seq: Int, label: String }`, inserts `(1, before)` and
creates an index on `label`. After closing and reopening, it updates that
same document to `(1, after)` and inserts `(2, other)`. On the final reopen,
`before` is absent, the `after` and `other` lookups return their respective
IDs and values, and a read ordered by `seq` returns both rows in order.
Record the creation IDs and verify their stability on update and reopen.
Compare exact IDs across engines only if the approved schema and identity
contract require that equality.

Run the common logical history separately in clean stores with the agreed
stock Go and Rust binaries. Capture each engine's selected `by_label` index
and indexed work on positive lookups. Contrast the same predicate before index
creation and check the missing old label after the update. Compare active
postings through an engine-appropriate observer. The old posting must become
inactive and the two current postings must resolve to the updated and inserted
IDs. Record any retained versions or tombstones with the corresponding engine's
storage rules. For each run, retain the exact source commit, executable digest,
feature flags, clean shutdown and restart receipts, rows, and physical observations. If the two stock engines disagree,
retain both results and ask the owners to resolve the expected behavior before
using the history to grade a candidate.

The existing Rust fixture cross-opens one Regolith store between the original
and a [partially ported Rust CLI](https://github.com/vive-code-lang/defradb) at pin
`76e33a06a85d4e5108a59f2aac92070df70e51de`. It exercises collection ID 240,
checks `indexFetches`, and compares rendered postings from `server-dump`.
Keep that storage-format control. The first Go/Rust comparison uses separate
stores until cross-engine file compatibility has its own agreed contract.
The historical pins above and the Rust-port pin refer to different builds.

The [bounded Vive document service](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/natural_rest_server/README.md)
provides a separate write/reopen control with checked schema, document
operations and query projection behind a C HTTP and journal host. It has no
public secondary-index route or indexed predicate. Use it to trace the
available Surface, Core and host behavior while the baseline owners decide
whether to extend it or use the indexed Rust-hosted port for the first slice.
The selected common history, pins and corpus owner are pending joint approval.
The [stock evidence map](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/tests/upstream/INDEXED-REOPEN.md)
maps the existing Rust cross-open assertions to the observations each stock
engine needs to supply.

At Vive `6bc97b910`, the Lean 4.19.0 compiler build and the service build with
Clang 18.1.8 exited 0. The [configured document example](https://github.com/vive-code-lang/vive/blob/6bc97b9104878d72937d7152fdc2b979cfb842a6/ports/defradb/natural_rest_server/example.py),
[batch example](https://github.com/vive-code-lang/vive/blob/6bc97b9104878d72937d7152fdc2b979cfb842a6/ports/defradb/natural_rest_server/batch_example.py) and
[registry group example](https://github.com/vive-code-lang/vive/blob/6bc97b9104878d72937d7152fdc2b979cfb842a6/ports/defradb/natural_rest_server/registry_group_reopen.py)
each exited 0 against that service. They observed a stable ID and updated
value after reopen, no journal change after a refused batch, successful batch
values after reopen, and rejection of duplicate physical collection ownership.
The Go and Rust indexed comparison still needs the approved binaries and
engine-specific observations.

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
