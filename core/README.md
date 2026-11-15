# Vive verified systems core

Core checks linked Vive procedures, executes their checked graph, and generates native workers. Start with the commands below. For compiler internals, read [DESIGN.md](DESIGN.md); for library APIs, use [checked declarations](design/checked-declarations.md) and [packages](design/packages.md). The [optimizer guide](tools/optimizer.md) covers inspection and replay.

Procedures declare entry and success/failure occupancy, loans and grants. Core admission produces checked SSA; the reference interpreter executes that graph and native C consumes its optimizer plan. The scheduler theorem covers its modeled machine, not arbitrary generated C, LLVM, the OS or hardware. See [the proof boundary](DESIGN.md#implementation-boundary).

Core includes checked [word collections](std/README.md), [generic owning collections](std/owned-collections.md), [resources](std/resource.md) and [read spans](examples/read-span.vive). Surface remains a separate frontend that supplies checked Core. The [compiler-scaling qualification](../benchmarks/results/2026-11-14-linear-compiler/README.md) covers finite workloads; general source-linear memory remains open.

## Try it

Run these commands from `core/`. Use the Lean version in [lean-toolchain](lean-toolchain). With a standalone distribution, set `LEAN_SYSROOT` to its installation directory and append its `bin` to `PATH` so the system C compiler stays first. The Lean project has no external package dependencies. On macOS arm64 with standalone Lean 4.19, set `MACOSX_DEPLOYMENT_TARGET=14.0` before building so the resulting executables run locally.

```sh
lake build
lake env lean Audit.lean
lake exe vive run examples/service.vive --lost-ack
lake exe vive run examples/service.vive --cancel
lake exe vive run examples/relay.vive
lake exe vive run examples/chain.vive
lake exe vive check examples/double-release.vive
```

The service combines the FIFO, a published cell, an owned buffer and a transaction. A lost acknowledgment reconciles to one finish receipt. Cancellation before the submission produces an abort receipt. The relay sends the word 713 to a worker over a bounded FIFO. The worker writes that word into its owned buffer and the parent reloads it after join. The graph walk returns digest 284 after visiting four nodes. The last command demonstrates the diagnostic for releasing a buffer a second time. The source syntax and the runnable library packages are described in the [examples guide](examples/README.md).

```sh
lake exe nativeC examples/service.vive > /tmp/vive-service.c
clang -std=c11 -O2 -pthread -DVIVE_OBSERVE=1 -Iruntime /tmp/vive-service.c runtime/runtime.c -o /tmp/vive-service
/tmp/vive-service --lost-ack
python3 bench/native/check.py
python3 bench/collections/check.py
python3 bench/collections/frames.py
```

Native clients can keep a checked slot store alive across requests or supply a reusable workspace for a copied word input. The generated header and the [host export specification](spec/SPEC.md#vc-013---the-selected-host-path-must-admit-the-values) describe ownership and disposal.

The C backend uses common checked workers behind service, callable and host wrappers. [Callable ABI](bench/native/README.md#calling-a-core-procedure-from-c-or-rust) · [Native support](runtime/README.md). The specialized indexer and table-walk timings are retained in [host results](bench/host/RESULTS.md) and [ordinary results](bench/ordinary/RESULTS.md); they are workload-specific historical measurements.

`lake exe nativeC tables FILE` writes one tab-separated row per public literal or computed table, in declaration order. Each row contains its name, unsigned word width in bits and checked decimal values. A C or Rust build can use those values in static initializers without running target code.

Rust callers use the same checked C procedures, optimizer and loop plans as C callers.
This command generates a portable worker and its Rust interface.

```sh
lake exe nativeC bind-rust spec/examples/host.vive /tmp/vive-host read_point vive_read_point
```

For a concrete host type, add `--host super::Binding` after `bind-rust`. Its field accessors and layout constants then have direct native link symbols. Compile the resulting C file with the headers in `runtime/` and link it into the Rust crate.
For a standalone executable, `tools/rust_host.py export FILE PROCEDURE > module.rs`
builds the archive and `tools/rust_host.py rustc --edition=2021 main.rs -o main`
supplies its link directory. Set `VIVE_RUST_LIB_DIR` to keep a build's archives together.
For Cargo, generate sources during preparation and compile the C for Cargo's target and profile.
[DefraDB build](../ports/defradb/build_bindings.rs)

A concrete host can supply `--members FILE`. Each line maps a Core field to a Rust
member, for example `Row.label name` or `Row.ready phase is u16 super::Phase::Ready`.
Rust checks the member type and supplies its offset. Unlisted fields use the host
trait and may observe interior state. A single-field root that lends a vector of
records can pass the slice directly. For a record whose projected fields have a
known representation, Rust selects a C worker specialization when its stride and
every observed offset match. This selection folds at Rust compile time. Function sections let the linker discard unused entries.

The standalone builder and the [DefraDB Cargo build](../ports/defradb/build_bindings.rs)
compile a small target Rust library for `String` and `Vec<String>` access. They use
offsets only when rustc lowers their public pointer and length methods to direct
loads. The Rust binding depends on that library's exact `alloc` types. Keep its
`.rlib` alongside the native archive when distributing these bindings. Compiling
the generated C with the ordinary runtime headers uses Rust getters for these
containers. [DefraDB member declarations](../ports/defradb/index_order_prefix/members.txt)

The interface lends word slices, bytes, mutable bytes and text directly.
The wrapper maps success-only outputs to `Option`, identical outputs on both exits to a status
tuple, and distinct payloads to `Result`. The native frame initializes only the fields live on
the selected exit. The binding encapsulates unsafe FFI. Consumers can link it as a separate
crate and forbid unsafe Rust in their application.

The opt-in `nativeOwn` target exports the separate experimental owning-host
profile for admitted non-Copy Rust values inside ordinary Vive owners. Its
[build/export guide](tools/host_owned/README.md) includes the renderer, target
geometry and provider obligations, with a standalone Queue/Pair example.

## Import provenance

This core was imported from the completed systems-language work at commit
`2e1614ad189f911498260097195af4cadc0c304f`. Its source namespace, CLI, C symbols
and examples now use Vive names. The original Git history is retained.
Raw benchmark tables, captured C/assembly/IR and experiment diffs are preserved
unchanged and retain their original labels; they are historical measurements,
not new measurements of this import. The parent repository's Python numeric
frontend and research atlas remain available through `../vive`.

For scoped byte-read and standard-library tests, see the [repository test map](../docs/repository-architecture.md#test-locations-and-entry-points).

### Native code generation and handwritten instructions

The checked optimizer establishes bounds, aliasing, dependence and refusal
behavior. Its C output uses ordinary loops, memory operations, fused math and
lane permutations. Pass the deployment CPU and optimization flags to Clang.
The native loop report describes size and speed plans. Workload profiles can
supply trip histories, replay widths and growth budgets. Host floating-point
admission and restoration live in [the platform adapter](runtime/ieee_control.h).

A Core module can declare a `private asm proc` to issue instructions directly.
The checker binds word operands and borrowed byte views, and checks both exits.
The assembler validates the target instructions and register clobbers. Grant
the declaring module with `--trust-asm-module FILE`. The author is responsible
for the memory accesses and register effects inside the block. Reference and
targets without an applicable variant take the refusal exit, which can call
the portable Vive implementation. [Instruction syntax](spec/SPEC.md#native-assembly)
· [One-word example](tests/integration/native_assembly/main.vive)

Select an implementation for an executable or an entire export graph with
`--use-module FROM TO`. For example, this builds the UUIDv5 port with SHA-1
instructions and produces a self-contained object.

```sh
sha=ports/defradb/sha1
core/.lake/build/bin/nativeC export ports/defradb/docid_v5/uuid.vive docid_v5 vive_uuid \
  --use-module "$sha/block.vive" "$sha/native_block.vive" \
  --trust-asm-module "$sha/native_block.vive" > /tmp/vive-uuid.c
cc -O3 -Icore/runtime -c /tmp/vive-uuid.c -o /tmp/vive-uuid.o
```

The same flags work with `export-many` and apply separately to each group in
`export-local`. Existing native libraries use `private foreign` and their own
`--trust-foreign-module` grant.
