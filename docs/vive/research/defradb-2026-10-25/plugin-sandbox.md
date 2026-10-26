# Vive as a DefraDB host and as a Lens plugin

Source audit, 25 October 2026. Rust baseline: 76e33a06a85d4e5108a59f2aac92070df70e51de. Go baseline: a19570c8200a4e4d98fb572183157e828379cb98. To inspect the actual Go bridge rather than infer it from call sites, this pass also resolved the pinned dependency host-go/v0.11.0 to sourcenetwork/lens commit 434867b1b2f16495a02320729a77b5c99eac0642 and read its Wasmtime, Wazero, pipe and SDK source through GitHub. No builds, tests, installs or source edits were performed.

## 1. The actual ABI is a small stream protocol

Rust's linker supplies one guest import: lens.next, taking no arguments and returning an i32 address. It supplies no WASI, filesystem, network, clock or randomness import. The host resolves a memory export, optional alloc(i32)->i32, and transform()->i32 or inverse()->i32. Allocation is required when input or parameters must be transferred. If parameters are configured, set_param(i32)->i32 must exist. See [host.rs][R-host] and [stage.rs][R-stage].

Addresses are unsigned wasm32 offsets carried in an i32, not native host pointers. Data records use one signed byte tag followed, for payload-bearing records, by a little-endian u32 length and JSON bytes. Tag 1 denotes JSON, 0 denotes nil, 127 denotes end of stream, and negative tags denote error text. Rust converts returned offset bits through u32 before indexing guest memory and checks the payload extent before allocating a host output buffer. See [guest.rs:1-112][R-guest].

| Guest boundary | Exact role in inspected Rust host |
| --- | --- |
| import lens.next: () -> i32 | Receive a record allocated in guest memory; suspends on input |
| export memory | Linear memory containing record bytes |
| export alloc: i32 -> i32 | Allocate input/parameter transport space |
| export transform: () -> i32 | Produce the next result record |
| export inverse: () -> i32 | Reverse-mode stream operation when selected |
| export set_param: i32 -> i32 | Consume parameter record and return status/result record |

A returned offset of zero is also treated as end of stream by the Rust stage loop. This sentinel is distinct from reading a nonzero record whose tag is nil. A generated adapter must reserve or otherwise honor the zero-offset convention.

The Go dependency defines the same 32-bit address transport and tags independently [module/protocol.go][G-protocol]. Its Wasmtime bridge provides one import and resolves the same exports [runtime.go:71-161][G-wasmtime]. A Vive plugin should implement this ABI directly; a Rust-native trait ABI, WIT component interface or generic C pointer ABI is not a drop-in replacement.

The protocol is a stream transducer. One transform invocation can consume zero, one or many inputs before returning an output. It can return nil, an error or end of stream. End of stream is not an empty JSON object and nil is not end of stream. The Go SDK exposes this as StreamOption and iterator input [sdk-rust:353-405][G-sdk-stream]. A Vive adapter must preserve those alternatives.

## 2. Ownership and copies are part of the contract

The Rust host serializes input documents to JSON, calls guest alloc, copies the record into guest memory, and transfers that allocation to the guest. Returned output is copied into a new host Vec before JSON decoding. Each pipeline stage performs this transfer; it does not hand a Rust object graph or borrowed Rust slice to the next guest. See [guest.rs:38-106][R-guest] and [stream.rs:81-91,120-123][R-stream].

The guest therefore needs an allocator or bounded arena plus a precise transport-buffer ownership policy. Input records must remain valid until consumed. Output must remain valid until the host has copied it. A valid implementation can keep output in an instance-owned scratch allocation until the next entry, but cannot return a pointer into a dead local value. No guest dealloc export is required by the inspected host, so adding one cannot be assumed to fix lifetime policy without changing the adapter.

There is a concrete reason to avoid copying SDK code mechanically: at the pinned Lens dependency, try_to_mem takes a pointer from a local Vec and returns it without the explicit ownership suppression used by its alloc helper [sdk-rust:241-259][G-sdk-output]. This is an unrun source-level lifetime concern, not a reproduced exploit. The proposed Vive shim should own its result buffer explicitly and face an allocation-reuse test.

A host callback can re-enter guest allocation. A borrowed host view of guest linear memory must not survive a guest call that can grow memory. Rust's adapter keeps a Memory handle and performs read/write operations through the store rather than retaining one host slice across such calls. Vive needs this ownership rule in its Wasm adapter; ordinary native borrow rules cannot automatically make external linear-memory growth safe.

## 3. The current Rust host already separates compile, instance and call lifetimes

Registered lenses hold compiled/prelinked modules. Each call holds an Arc of its pipeline, and each stage creates its own Store and fresh Instance. Removing a registered lens does not invalidate an in-flight call. A shared engine/linker is built lazily, avoiding engine construction for a database that never registers a lens. See [wasm.rs:1-11,104-121][R-wasm] and [shared_engine.rs:17-54][R-shared].

CallStream owns the stage futures and an optional permit. Dropping the stream stops its local work; finish drops stage stores, the pipeline hold and permit. A failed stage yields an error then ends the stream [stream.rs:19-29,94-129][R-stream]. This is local cancellation, not rollback of every input already observed or output already consumed.

The Go Wasmtime runtime supports reusing the same instance across nonconcurrent pipeline stages by replacing the next callback. Its Reset builds fresh instance handles and explicitly closes the old Wasmtime store, because native Wasm memory lives outside the Go heap and cannot rely on timely Go GC. Wazero also recreates and closes the old runtime on reset. See [Go Wasmtime:192-225][G-wasmtime] and [Go Wazero:205-238][G-wazero]. Do not assume equivalent state-sharing or reset semantics merely because both hosts accept the same module.

## 4. Resource limits are several independent mechanisms

The low-level Rust WasmTransformStore::new applies no resource limits. The DB factory instead calls default_store/default_store_on, which selects restrictive limits: configured memory_size 64 MiB, one million fuel units, two epoch ticks, a 100 ms tick period and a run-to-completion concurrency bound based on cores. See [DB factory][R-db-factory], [engine factory][R-default], [sandbox.rs:14-65][R-sandbox]. It would be wrong to describe the production DB path as unbounded simply because the low-level constructor is unbounded.

Fuel and ticks are replenished when the guest consumes an input document and on the first end-of-input observation, allowing end-of-stream aggregation work. Repeated calls to next after end of input do not replenish them. Repeated transform calls that generate output without taking input do not obtain a fresh budget. Epoch callbacks yield and eventually trap; waits do not consume the next execution slice. See [host.rs:38-55][R-host] and [call/mod.rs:83-159][R-budget]. The clock must make progress for epoch interruption to work, so the configured period should not be advertised as an independently verified hard wall-clock deadline.

Intermediate channels account for bytes with a nominal one-MiB budget. A larger document charges the entire budget and passes alone. This limits queued documents but is not a one-MiB maximum document size or a total-process memory bound. Host serialization buffers, guest output copies, compiled code, stage count and collected output vectors also consume memory. transform_json collects all results; streaming and batch APIs have different memory behavior [channel.rs][R-channel], [wasm.rs:124-175][R-wasm].

Run-to-completion pipelines acquire all their permits together. Streaming calls do not hold those permits, because waiting on a source that itself needs a Lens permit would create a hold-and-wait deadlock. This is a library admission policy, not something that follows automatically from memory safety [shared.rs:114-125][R-permits].

The inspected Go dependency creates a default Wasmtime engine/store with no explicit fuel/epoch configuration. Its Wazero adapter executes under context.TODO. The Go database's outer context therefore does not establish that a non-returning guest computation will be interrupted [G-wasmtime][G-wazero]. These are source observations, not measured timeout behavior.

## 5. Why safe source and effects do not replace the sandbox

A Vive plugin may be generated safely, but the host can also load third-party or malformed Wasm. Effect checking of one compiler's output does not validate arbitrary modules, compiler bugs, unsafe SDK code or malicious record lengths. An infinite loop can be memory-safe. A valid allocator can still consume all available memory. A perfectly typed output can violate database semantics.

The small import surface limits available authority, while runtime validation, extent checks, fuel, time admission and memory policy limit damage. These remain necessary when the plugin source is Vive.

Host-side decoding also needs its own limits. The pinned Go pipe reader allocates the record's declared length before reading its bytes [pipes/protocol.go:32-64][G-pipe]. Rust checks a returned payload against guest-memory size first [R-guest]. A guest-memory limit alone does not bound every host allocation performed while decoding guest output.

Module compilation and loading are separate host effects. Rust compiles modules at registration, and loading a path reads a host file; these are not guest file capabilities. The call's fuel budget does not measure compilation CPU or compiled-code memory. A full hostile-module deployment needs a registration budget as well as an execution budget. That is an operational conclusion from the source boundaries, not an implemented new policy.

## 6. Migration semantics are broader than one function call

Go builds lazy version-junction pipelines and applies forward or inverse modules along history edges. Unknown versions can traverse a passthrough pipe to preserve order [Go internal/lens/lens.go:133-238][G-history]. Rust's single-document migration walks schema history and runs transform_doc, which returns the first output; producing no output is an error at that interface. The general JSON/stream API can return many results and nil, while the document API requires object-shaped output [Rust store.rs:86-126][R-store], [wasm.rs:222-229,299-312][R-wasm].

Do not represent every Lens API as a pure one-to-one row map. A planner cannot push filters or limits through an arbitrary stateful/aggregating migration without a justified law. Nor does an inverse export prove mathematical invertibility: that is an application property to test.

A trap is reported as TimeLimit, FuelLimit or WasmExecution. The stage stream ends after failure. A retry creates a new call/instance and can replay inputs; whether replay is legal depends on the database operation and externally consumed output. Import isolation makes deterministic replay easier, but floating semantics, allocation failures, state/reset policy and stream ordering still need fixed contracts.

## 7. Two different Vive deliverables

**Vive as a Lens authoring language:** emit wasm32 with this exact import/export/record ABI; support JSON values, records, strings, stream alternatives, stateful iteration and a bounded allocator. Generated shims own transport buffers and preserve nil/error/EOS distinctions. This can be a small integration milestone without implementing a database runtime.

**Vive as the database implementation:** keep the existing Rust Lens host behind a typed adapter initially. Preserve compiled-module, instance, call and registration lifetimes; expose a fallible cancellable stream; keep resource quotas and execution errors observable. Count Wasmtime and its compiler in any full-feature deployment measurement. A lean build can omit them only if the compared feature set omits migration execution.

The two routes complement the first planner port. A tiny Vive-produced Wasm module proves one plugin ABI, not Rust-native borrowing, scheduler compatibility, full DefraDB parity or a smaller complete database deployment.

## Focused acceptance cases

Test empty input versus one nil input; zero/many outputs; parameter failure; absent inverse; wrong export signature; malformed tag; out-of-bounds or overflowing payload length; input memory growth; output lifetime under allocator reuse; end-of-stream aggregation; output without input progress; fuel exhaustion; clock interruption; oversized single documents; stream cancellation; removal during a live call; reset after failure; and matching forward/inverse history behavior. Run the same independently authored fixtures through both pinned hosts. Existing source tests cover several cases, but this research did not execute them.

[R-host]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/lens/src/engine/call/host.rs#L19-L56
[R-stage]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/lens/src/engine/call/stage.rs#L25-L119
[R-guest]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/lens/src/engine/call/guest.rs#L1-L112
[R-stream]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/lens/src/engine/call/stream.rs#L19-L129
[R-wasm]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/lens/src/wasm.rs
[R-shared]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/lens/src/wasm/shared_engine.rs#L17-L54
[R-db-factory]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/db/src/database/mod.rs#L807-L824
[R-default]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/lens/src/engine/mod.rs#L52-L80
[R-sandbox]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/lens/src/engine/sandbox.rs#L14-L65
[R-budget]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/lens/src/engine/call/mod.rs#L83-L159
[R-channel]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/lens/src/engine/call/channel.rs
[R-permits]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/lens/src/engine/shared.rs#L114-L125
[R-store]: https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/lens/src/store.rs#L86-L126
[G-protocol]: https://github.com/sourcenetwork/lens/blob/434867b1b2f16495a02320729a77b5c99eac0642/host-go/engine/module/protocol.go#L12-L65
[G-wasmtime]: https://github.com/sourcenetwork/lens/blob/434867b1b2f16495a02320729a77b5c99eac0642/host-go/runtimes/wasmtime/runtime.go#L30-L225
[G-wazero]: https://github.com/sourcenetwork/lens/blob/434867b1b2f16495a02320729a77b5c99eac0642/host-go/runtimes/wazero/runtime.go#L74-L238
[G-pipe]: https://github.com/sourcenetwork/lens/blob/434867b1b2f16495a02320729a77b5c99eac0642/host-go/engine/pipes/protocol.go#L32-L64
[G-sdk-stream]: https://github.com/sourcenetwork/lens/blob/434867b1b2f16495a02320729a77b5c99eac0642/sdk-rust/src/lib.rs#L353-L405
[G-sdk-output]: https://github.com/sourcenetwork/lens/blob/434867b1b2f16495a02320729a77b5c99eac0642/sdk-rust/src/lib.rs#L241-L259
[G-history]: https://github.com/sourcenetwork/defradb/blob/a19570c8200a4e4d98fb572183157e828379cb98/internal/lens/lens.go#L133-L238
