# Deployment reach and binary-size design

The deployment study built the arithmetic kernel as a Linux shared library and a bare Wasm module using the Python frontend and Clang. Its target matrix describes what the team tested and what it proposed at that stage. For platform support and release checks, see the [CPU target guide](../spec/CPU.md). For the kernel measurements, see the [artifact table](12-results.md#checked-arithmetic-artifacts) and [size attribution](14-size-optimization.md).

## Target and capability matrix

| Target | Priority | Build/link dependency | Host/capability contract | Validation here |
| --- | --- | --- | --- | --- |
| Linux x86-64 native | First | Clang bridge; LLVM/rustc candidate later | OS process/files/sockets only through adapters | Arithmetic shared library tested; full executable/service unrun |
| Linux ARM64 native | Next | Target LLVM backend, linker, sysroot | Native resource/task adapters | Unrun |
| macOS x86-64/ARM64 | Next | Apple SDK/toolchain and linker | Framework, signing and distribution rules | Unrun |
| Windows x86-64/ARM64 | Next | Windows SDK, ABI/linker/import libraries | Windows handle/error/I/O adapters | Unrun |
| Browser Wasm | First portable kernel | wasm32 Clang + Wasm linker; JS adapter | Explicit imports; no ambient filesystem or raw TCP | Bare kernel tested in Node, not a browser application |
| WASI 0.2 components | Next | Version-pinned component tools and runtime | Explicit preopens, network policy, component resources | Unrun |
| WASI 0.3 components | Experimental profile | Version-pinned async component tooling/runtime | Native async component ABI; separate from 0.2 | Unrun |
| Edge/server Wasm | Host-specific | Vendor runtime/bindings | Per-host socket, storage, clock, CPU budgets | Unrun |
| iOS/Android integration | Later | Static/shared library, mobile SDK, signing/NDK | Host app owns lifecycle and permissions | Unrun |
| Embedded/freestanding | Later | Target linker script/startup and allocator policy | No assumed OS, network, threads or unwinding | Unrun |

Cross-compilation success means producing and executing a target artifact with a pinned adapter on a clean runner; a compiler accepting a target triple is insufficient. Record sysroot downloads, SDK licensing, setup commands, cross-build failures, emulator/device versions and required dynamic libraries. OS/package distribution rules are verified when that target is implemented, not predicted from source portability.

## Wasm environment distinctions

Bare Wasm provides computation, linear memory and declared imports. Browser integration needs JavaScript glue and browser-specific storage/network APIs. Networking may require WebSocket, WebTransport or another supported adapter; do not assume native libp2p TCP works unchanged. Threads/shared memory need browser security/hosting conditions; [MDN documents secure contexts and cross-origin isolation](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Global_Objects/SharedArrayBuffer). Offer a single-thread profile with explicit capability reporting, not a silent promise of equivalent CPU parallelism.

WASI 0.2 and 0.3 have separately versioned interfaces. The [current roadmap](https://wasi.dev/roadmap) documents 0.3 async component changes; pin a supported runtime and test cancellation/resource adapters for each. Browser components require appropriate adapters rather than assuming WASI is built into the browser. Component resources have ownership handles, but fallible/async protocol close still needs an explicit method and error outcome.

Avoid Wasm GC or exception proposals as mandatory MVP dependencies. Allocation uses explicit linear-memory allocators in the candidate core. Bounds checks inside source data structures are still needed: a Wasm sandbox protects its host, not every guest object from other guest writes. Host exceptions must be converted at the boundary or terminate under a documented policy.

## Size mechanisms and costs

Reachability starts at declared exports and runtime roots. Exporting every function, registering every serializer, retaining dynamic reflection tables, or importing a large interpreter can keep otherwise dead code. Attribute sections/symbols and identify each root. Use function/data sections, linker GC, LTO where measured, optional package features, split debug information and opt-in reflection. Never remove required error paths, overflow checks, authentication, encryption or protocol variants to improve the score.

Shared generic bodies trade code duplication for dictionaries, indirect calls and possible lost inlining. Monomorphize only where measured throughput wins justify retained bytes and build time. Arena allocation can reduce allocator traffic while retaining memory until region end; report peak memory. No mandatory collector or scheduler is needed for a pure function, but a full database still needs storage, transport, crypto, codecs and operational code.

Smallest artifacts, lowest startup, fastest compilation, highest throughput and minimum memory are separate objectives. `-Oz` can produce a larger native file than `-O3` because layout and optimization choices differ; the experiment already demonstrates that possibility. Keep safety semantics fixed, publish a Pareto comparison, and select the profile per workload rather than naming a universal winner.

## Required accounting

Report executable bytes, unstripped bytes, optional debug symbols, linked static code, shared libraries, component adapters, JS glue, sidecar runtimes, configuration/data assets, compressor size and cold installed footprint. Application-only bytes may be reported if labeled, but cannot stand in for the full footprint. Compression is transfer size, not executable size. Do not charge a shared host to one language and omit it for another.

For each artifact record source/lock hashes, tool versions, features, ABI, safety settings, build command, target, exports/imports, dynamic dependencies and correctness fixture results. Cold-start measurements must state whether runtime startup, filesystem cache, network discovery and database initialization are included. Peak RSS and Wasm linear memory are distinct measurements. All of those full-application measurements remain unrun here.

## Current measured boundary

`./vive experiment size` tests equivalent checked sum-of-squares kernels using independent integer-formula fixtures. The native artifacts are loadable shared libraries with no inspected `DT_NEEDED` entries; they still need a loader and caller. The Wasm artifact has no WASI integration. Rust and C-bridge exports are matched for the native fixture. [Raw results](results/size.json) retain exact commands, bytes and hashes. A smaller Wasm kernel cannot establish a smaller complete DefraDB deployment.

The [size follow-up](14-size-optimization.md) reduces the native size profile from 13,256 to 1,848 bytes through checked arithmetic intrinsics, LLD layout and a bounded optimization search. Equally linked direct-trap Rust controls use 1,904 bytes. Keep this modest comparison separate from the much larger improvement over our earlier artifact. Default unwind metadata and both exports remain present; explicit export narrowing or unwind omission changes the deployment contract and is reported separately.

The controlled 64-layout experiment supports shared bodies plus selected hot specialization, with validated index facts and retained signed-sum checks. It does not prove arbitrary generic footprint is constant. For real Defra bundles, attribute the retained Wasmtime compiler/runtime before selecting interpreter/AOT/JIT strategies; preserve sandboxing, accepted module features and arbitrary new-module handling, and count all external compilation paths. No full-bundle reduction has been measured.
