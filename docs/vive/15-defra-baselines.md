# From tiny kernels to pinned DefraDB baselines

The baseline study built the Go and Rust applications at the revisions below, inspected the code in the resulting binaries and tested a single arithmetic operation from the database. The CLI builds enabled different features, so their sizes cannot establish a saving at equivalent functionality. For components with runnable Vive implementations, see the [DefraDB port](https://github.com/vive-code-lang/defradb).

## Fixed sources and toolchains

The isolated checkouts are under `.research-cache/defradb-{go,rust}-baseline`. The original adjacent repositories are untouched. Pins remain the identities established in the initial parity plan; they are not a rolling comparison of current remote heads. Rust 1.98.0 and Go 1.26.10 were installed/selected for these builds. The default Rust toolchain remains unchanged. Prior arithmetic research used rustc 1.87.0 and is retained as a separate historical experiment.

| Baseline | Commit | Build state |
| --- | --- | --- |
| go | `a19570c8200a4e4d98fb572183157e828379cb98` | builds-and-smoke-passed |
| rust | `53981f6b4b1b73bdcb5acfa793e49c1aeca01b14` | builds-and-smoke-passed |

The Rust release profile already uses optimization level 3, fat LTO, one codegen unit, symbol stripping and overflow checks, with size optimization for Wasmtime/Cranelift packages. The Go baseline uses upstream `make build` with `-trimpath` and its version linker values. Its stripped control changes debug/symbol metadata only. Build concurrency is bounded to two; wall time includes network, caches and host contention and is not a language compile-speed comparison.

## Actual application artifacts

| Artifact | File bytes | Executable section bytes | Direct dynamic dependencies |
| --- | ---: | ---: | --- |
| Go upstream make CLI | 281,161,648 | 96,222,713 | libresolv.so.2, libm.so.6, libgcc_s.so.1, libc.so.6, ld-linux-x86-64.so.2 |
| Go CLI stripped control | 196,310,904 | 96,222,713 | libresolv.so.2, libm.so.6, libgcc_s.so.1, libc.so.6, ld-linux-x86-64.so.2 |
| Rust upstream release CLI | 60,249,696 | 46,974,969 | libdbus-1.so.3, libgcc_s.so.1, libm.so.6, libc.so.6 |

These are file sizes, not complete installed footprints or RSS. Runtime libraries, required assets and external services still count in a deployment study. A static archive size is also not the size of code retained by a final executable. `--help` smoke tests establish that the CLI can launch, not database correctness.

Capability bundles are deliberately named: the Rust default CLI carries libp2p and Lens; its optional `release-full` adds Postgres, Vera and Orbis. Default full FFI carries native, Wasmtime, Vera and libp2p. The Go default is not automatically equivalent to either Rust CLI bundle. Runtime versions and implementation capabilities also differ. No size ratio between those rows is claimed as a parity result.

This round builds the default CLIs. Rust release-full CLI and full FFI application builds remain unrun; the optional `--full` driver mode is available for the next bundle study. The experimental counter archive is not the existing database FFI library.

## Retained code and metadata

Attribution uses the union of executable symbol ranges, avoiding double-counting aliases. Owners are demangled symbol prefixes; Go binaries can contain native Rust/C++ code. Generic wrappers, inlining and LTO prevent a prefix total from being an exact causal dependency cost. Removing a dependency cannot be assumed to save the sum of all its apparent symbols. Raw nm output is reproducible and its hash is recorded.

### Go upstream make CLI

| Symbol prefix | Unique executable bytes | Symbols |
| --- | ---: | ---: |
| `github.com/aws/aws-sdk-go-v2/service/s3` | 3,075,606 | 2,772 |
| `native-prefix/cranelift_codegen` | 2,375,075 | 4,268 |
| `native-prefix/core` | 1,752,594 | 9,844 |
| `github.com/sourcenetwork/acp_core/pkg/pulsar/types` | 1,672,503 | 5,901 |
| `native-prefix/wasmtime` | 1,354,195 | 3,865 |
| `native-prefix/cranelift_assembler_x64` | 1,323,937 | 2,635 |
| `native-prefix/wasmparser` | 1,305,238 | 4,487 |
| `native-prefix/alloc` | 1,191,288 | 7,678 |
| `native-prefix/wast` | 1,084,105 | 2,749 |
| `native-or-unclassified` | 925,517 | 2,560 |
| `native-prefix/tokio` | 841,372 | 3,445 |
| `cosmossdk.io/api/cosmos/group/v1` | 782,259 | 2,919 |
| `github.com/cockroachdb/pebble` | 739,059 | 1,273 |
| `github.com/sourcenetwork/vera/api/vera/acp` | 720,961 | 2,539 |
| `github.com/sourcenetwork/acp_core/pkg/types` | 714,940 | 2,822 |

Largest file-backed sections:

| Section | File bytes |
| --- | ---: |
| `.text` | 96,221,617 |
| `.gopclntab` | 66,300,094 |
| `.strtab` | 31,848,958 |
| `.rodata` | 27,428,888 |
| `.debug_info` | 17,609,353 |
| `.debug_loclists` | 9,986,183 |

### Rust upstream release CLI

The symbol-bearing diagnostic build has identical executable-section hashes compared with the shipping build. Its strip policy is recorded separately. Attribution describes the identical code bytes.

| Symbol prefix | Unique executable bytes | Symbols |
| --- | ---: | ---: |
| `db` | 6,279,984 | 2,365 |
| `core` | 6,237,595 | 17,263 |
| `p2p` | 3,009,195 | 1,071 |
| `query` | 2,819,245 | 1,419 |
| `cli` | 1,970,085 | 438 |
| `cranelift_codegen` | 1,387,722 | 1,894 |
| `alloc` | 1,225,157 | 3,997 |
| `regolith` | 1,020,604 | 813 |
| `netlink_packet_route` | 902,355 | 534 |
| `defra_http` | 858,122 | 268 |
| `serde_json` | 846,568 | 844 |
| `tokio` | 832,747 | 1,747 |
| `hashbrown` | 745,574 | 1,284 |
| `h2` | 678,452 | 383 |
| `defra_p2p_adapter` | 641,168 | 225 |

Largest file-backed sections:

| Section | File bytes |
| --- | ---: |
| `.text` | 46,974,529 |
| `.eh_frame` | 3,557,164 |
| `.rodata` | 3,446,408 |
| `.gcc_except_table` | 2,338,228 |
| `.rela.dyn` | 1,908,240 |
| `.data.rel.ro` | 1,466,848 |

The Go dependency lock includes `wasmtime-go/v35`; native `wasmtime` and `cranelift_codegen` symbol prefixes are present in the final Go executable. The Rust Lens manifest requests Wasmtime ^49.0.2; the pinned Cargo.lock and actual default CLI dependency graph resolve **49.0.4**, with Cranelift 0.136.4. Distinguish a manifest constraint from a locked build version. This makes the execution/compiler boundary a concrete retained-code investigation across both implementations. It does not prove that either engine can be removed or exchanged while retaining all behavior.

### Where the Rust result changes the priority

The actual default CLI attributes the largest named prefixes to database, core generic support, P2P and query code. Wasmtime/Cranelift/Pulley/regalloc-prefixed code totals 2,895,513 bytes. This is not exact engine removal cost: generic or inlined engine work can be charged elsewhere. It does show why assuming a dominant JIT cost before attribution was premature.

Normalizing only explicit generic type arguments finds 852 repeated function families containing 10,316,116 unique executable bytes. Receiver/trait identities stay distinct and overlapping aliases count once. These are real code-growth families, not a count of dead or removable bytes.

| Generic function family | Physical bodies | Retained executable bytes |
| --- | ---: | ---: |
| `core::ptr::drop_glue::<...>` | 13,736 | 3,542,527 |
| `core::slice::sort::stable::quicksort::quicksort::<...>` | 169 | 767,398 |
| `core::slice::sort::stable::drift::sort::<...>` | 169 | 398,461 |
| `tokio::runtime::task::raw::poll::<...>` | 231 | 305,951 |
| `schema::collection::deserialize_null_as_empty_vec::<...>` | 20 | 139,830 |
| `<db::index::vector::engine::hnsw::Hnsw<db::index::vector::store::kv::KvNodeStore<datastore::multistore::NamespaceView>>>::insert::<...>::{closure#0}` | 9 | 122,147 |
| `cranelift_codegen::isa::pulley_shared::lower::isle::generated_code::constructor_lower::<...>` | 2 | 105,100 |
| `<workers::worker::shared::Job>::new::<...>::{closure#0}::{closure#0}` | 87 | 104,862 |
| `tokio::runtime::task::raw::drop_join_handle_slow::<...>` | 205 | 84,584 |
| `core::slice::sort::unstable::quicksort::quicksort::<...>` | 36 | 79,470 |

Long display labels are abbreviated; full normalized families and example symbols are in the raw data. Ordinary drop glue and stable sorting are concrete next sharing experiments. A descriptor must preserve field layout, destruction order, initialized-state flags, variant selection, comparator semantics and unwind behavior. Fallible/async must-finalize resources remain a separate language obligation; ordinary destructor sharing is not a proof of protocol completion. Dictionary bytes, indirection, build time and useful-work performance must be measured. Rust can implement comparable sharing policies. [Raw family inventory](results/defra-retained-families.json).

### Conservative linker control

Status: **built-and-help-smoke-passed**. The only added linker option is `--icf=safe`, with the same pinned default CLI capabilities, source, locks and release profile. This is a Rust control, not a language rewrite.

Original file: 60,249,696 bytes. Safe-ICF control: 60,249,696 bytes. Difference: 0 file bytes and 0 executable-section bytes. Direct dynamic dependencies and exports match; RELRO/NX checks and the launch smoke pass. Full integration/FFI, workload throughput, startup and RSS remain unrun for this control.

Conservative post-link identical-code folding produced no reduction in this tested build. Layout-aware sharing before monomorphization is the next experiment; the family inventory alone cannot establish its benefit.

[Exact linker-control command and result](results/defra-linker-control.json).

## Upstream checks that actually ran

| Language | Check | Result |
| --- | --- | --- |
| go | `cli-smoke` | passed |
| go | `stripped-smoke` | passed |
| go | `crdt-unit-tests` | passed |
| rust | `cli-smoke` | passed |
| rust | `crdt-tests` | passed |

The Go core/crdt package has three top-level tests at this pin; they cover base keys and delta document-ID encoding. A preliminary `-run Counter` command selected no tests and is not counted as validation. The Rust crdt library target passes ten tests, primarily priority/context checks. These baseline checks do not exercise a replacement implementation. The separately added operand FFI fixture below does compare candidate output with the pinned merge. Full integration/FFI, mixed-node, migration, recovery and capability-parity suites remain unrun against Vive.

## First Defra-specific source primitive

Pinned Rust stored-document and storage merge code explicitly uses wrapping Int64 addition. Pinned Go counter merge adds signed integers with Go overflow behavior. Treating that operation as ordinary checked addition would change valid database behavior at the integer boundary. The full counter also validates documents, decodes values, persists state and relies on upstream delivery deduplication.

The arithmetic frontend now implements the explicit intrinsic `wrapping_add(a: i64, b: i64) -> i64`. It uses defined unsigned modulo arithmetic and copies the resulting bits into i64 on the tested 64-bit two's-complement targets. Ordinary `+` still traps on overflow in every profile. No global safety switch is weakened. The intrinsic name is reserved and argument types/arity are checked.

```text
pub fn merge_int64_operand(current: i64, increment: i64) -> i64 {
    return wrapping_add(current, increment);
}
```

The [tested source snapshot](data/defra-counter.vive) passed **2,169 input pairs** against an independent Go signed-addition oracle, a Rust 1.98 wrapping-addition control and a Python modulo model. Native and Wasm execute the same pairs in development, size and speed profiles. Decimal strings preserve i64 boundary values across JavaScript JSON. Each native profile additionally checks 512 random associativity triples, commutativity and identity. Sampling is not a formal proof.

| Profile | Candidate native shared file | Bare Wasm file | Pair cases per target |
| --- | ---: | ---: | ---: |
| dev | 4,392 | 1,349 | 2,169 |
| size | 1,752 | 87 | 2,169 |
| speed | 1,760 | 87 | 2,169 |

The native Rust scalar reference is 1,784 bytes with the matched linker and unwind policy. This leaf operation is tiny in both implementations; file metadata can dominate such differences. It is not evidence of a material database reduction or superior throughput. No wrapping counter performance claim is made.

Three invalid intrinsic uses are rejected: wrong type, wrong arity, and redefining the reserved intrinsic. Existing ordinary-arithmetic overflow, short-circuit, evaluation-order and resource regressions still pass.

**Boundary:** this is an operand arithmetic function, not a complete CRDT or an integrated replacement. It does not implement delivery deduplication, delta decoding, CBOR/document encoding, storage, validation or Float32/Float64 semantics. In particular, applying the same increment twice still adds it twice; idempotency remains an upstream obligation. The primitive has not been wired into the pinned database FFI or its integration suite.

## Native FFI comparison with the pinned implementation

Status: **passed**. The added harness links the compiled Vive primitive as a native static archive into a Rust test of the unchanged pinned `document` crate. It compares 2,169 scalar pairs against `StoredDocument::apply`, checks complete stored-document encodings, rejects malformed operand lengths before the FFI call, and confirms that repeated delivery still requires upstream deduplication.

All three fixtures pass. The unchanged upstream encoder serializes both expected and candidate records; this validates operand bits in the actual stored format, not a new encoder. The harness is separately hashed and added as an untracked test in the owned isolated checkout; tracked implementation files and Cargo.lock remain unchanged. The unsafe boundary carries only i64 arguments/results. Byte slices are validated and decoded by the Rust harness before entering it; the language frontend does not yet implement safe spans. This is an executed FFI/reference comparison, not a replacement of a shipping database path or its public FFI API.

Reproduce with `.venv/bin/python experiments/defra_counter_ffi.py`. [Fixture/build/test evidence](results/defra-counter-ffi.json).

## Next experiments

1. Freeze capability-specific acceptance manifests and run the complete existing suites against each baseline bundle. Baseline compilation and smoke checks are insufficient. Include an O3/Os/Oz release-profile frontier on representative correctness and useful-work workloads before attributing gains to a new language.
2. Prioritize descriptor-shared ordinary destruction and representation-compatible sort/comparator bodies using the observed family inventory. Preserve semantics and measure dictionaries, throughput and build cost against equally tuned Rust. Keep Lens engine substitution as a separate capability/sandbox-parity experiment.
3. Introduce an audited byte-span/FFI adapter and validate canonical encodings and content IDs, then wire a kernel into the existing independent harness. The current scalar interface does not cover those representations.
4. Compare shared/hybrid code generation and workload-selected specialization on real query/storage kernels, retaining tuned Rust as the control.

## Reproduction

Start in a disposable copy of the Vive repository with a Python environment in `.venv`. The commands fetch both database sources and toolchains, write reports under `docs/vive/results/` and regenerate this page. For the counter probe alone, see the [experiment guide](../../experiments/README.md).

```bash
# Create isolated checkouts; do not replace an existing working directory.
git clone --filter=blob:none --no-checkout https://github.com/sourcenetwork/defradb.rs.git .research-cache/defradb-rust-baseline
git -C .research-cache/defradb-rust-baseline checkout --detach 53981f6b4b1b73bdcb5acfa793e49c1aeca01b14
git clone --filter=blob:none --no-checkout https://github.com/sourcenetwork/defradb.git .research-cache/defradb-go-baseline
git -C .research-cache/defradb-go-baseline checkout --detach a19570c8200a4e4d98fb572183157e828379cb98
rustup toolchain install 1.98.0 --profile minimal --no-self-update
GOTOOLCHAIN=go1.26.10 go version
.venv/bin/python experiments/defra_baseline.py go --build
.venv/bin/python experiments/defra_baseline.py rust --build --full
./vive experiment defra-counter
./vive verify
.venv/bin/python scripts/build_defra_report.py
```

Use `--resume` to reuse passed steps and retain failed attempts in the result. The source pin and tracked cleanliness are checked. Build outputs, logs, symbol listings and diagnostic files stay under ignored `experiments/out/defra-baseline`. Toolchain downloads may require network retries; this host used rustup's documented curl backend after the default download path failed. No TLS checks, manifest requirements or source locks were disabled.

Raw records: [Go baseline](results/defra-baseline-go.json), [Rust baseline](results/defra-baseline-rust.json), [counter primitive](results/defra-counter.json). Exact commands, scoped environment overrides, artifact hashes, dependency identities, source hashes, checks and failures are retained.

Source references: [Go counter](https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/core/crdt/counter.go), [Rust stored-value merge](https://github.com/sourcenetwork/defradb.rs/blob/53981f6b4b1b73bdcb5acfa793e49c1aeca01b14/crates/document/src/stored.rs), [Rust storage merge](https://github.com/sourcenetwork/defradb.rs/blob/53981f6b4b1b73bdcb5acfa793e49c1aeca01b14/crates/storage/src/backends/regolith/merge/mod.rs), [Rust release profile](https://github.com/sourcenetwork/defradb.rs/blob/53981f6b4b1b73bdcb5acfa793e49c1aeca01b14/Cargo.toml), [rustup download backend](https://rust-lang.github.io/rustup/network-proxies.html).
