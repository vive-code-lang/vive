# Exporting Core native workers

Start in `core/` for the standalone and callable examples. The C and Rust interfaces enter the same checked workers.

Use [native debugging](../design/debugging.md) to retain source locations and procedure names in executable and library builds.

## Standalone programs

`nativeC` checks the same Core program as `vive check-exe` and emits C11 for Linux LP64 and Clang. Programs can use ordinary procedures, owned buffers, channels, publication and transaction settlement together. Run from `core/`.

```sh
lake build nativeC
.lake/build/bin/nativeC examples/service.vive > /tmp/vive-service.c
clang -std=c11 -O2 -pthread -DVIVE_OBSERVE=1 -Iruntime /tmp/vive-service.c runtime/runtime.c -o /tmp/vive-service
/tmp/vive-service --lost-ack
.lake/build/bin/nativeC reference examples/service.vive --lost-ack
```

All linked procedures are checked. Only procedures reachable by calls, tails and forks from `main` are emitted, together with the native libraries required by those procedures and the host grants.

Each procedure receives a slice of ownership rows and a separate array of machine words. A call passes a prefix and preserves the caller’s suffix. A fork splits both arrays at the same index and joins both children. Self tail calls use a jump, and mutually recursive tails use Clang’s `musttail`. Finite closure dispatch lowers to word comparisons and direct calls. The native program carries no runtime type tag for an owner or protocol state.

## Calling a Core procedure from C or Rust

`nativeC export` emits a function with a C calling convention. For the [DefraDB ordering procedure](../bench/defradb-ordering/ordering.vive), run from `core/`:

```sh
lake exe nativeC export bench/defradb-ordering/ordering.vive can_be_ordered_by_index vive_ordering > /tmp/ordering.c
clang -O2 -std=c11 -shared -fPIC -pthread -Iruntime /tmp/ordering.c runtime/runtime.c -o /tmp/ordering.so
```

```c
bool vive_ordering(const uint64_t *words, size_t word_count, uint64_t *result);
```

The caller provides a readable slice for the duration of the call and writable result storage. A zero-length slice may have a null data pointer. The wrapper allocates a private copy, so checked code can mutate, grow, or replace its owner. A successful call writes one result word. An allocation refusal or checked error returns false and leaves the output untouched.

This ABI admits procedures whose first slot is an owner and whose other input slots are vacant. Both exits return an owner in slot zero and a word in slot one. All other slots must be vacant. The wrapper releases the returned owner and clears saved scalars on either exit. Resource-library operations are available through the standalone host. The word-buffer export accepts reachable heap/word procedures with no external capabilities. As with standalone execution, a nonterminating client can run indefinitely, and failure to allocate host bookkeeping can end the process.

The [entry theorem](../Vive/BufferExport.lean) starts with a represented private copy and proves heap accounting through the modeled release of the returned owner on either exit. Native pointer validity and translation to C are host responsibilities. The initial copy is part of the cost of every call.

## Generate the C interface from a module

The [inspection procedure](../tests/integration/checked_optimizer/members.vive) indexes a borrowed array, follows a nested field and calls an imported helper. Its [binding](../tests/integration/checked_optimizer/members.c-host) connects the logical fields to [the caller's structs](../tests/integration/checked_optimizer/members.h). Clang resolves member offsets and array strides. Run from `core/`.

```sh
f=tests/integration/checked_optimizer
out=/tmp/vive-inspect
lake exe nativeC export-many --interface "$out/api.json" "$f/members.vive" "$out" \
  --public-prefix vive_ --c-host "$f/members.c-host"
clang -std=c11 -O2 -Iruntime -I"$f" -c "$out/vive_inspect.c" -o "$out/vive_inspect.o"
```

Include `vive_inspect.abi.h` in the caller. It declares the entry with the provider's `const struct batch *` arguments. In this example `borrow Group active` names the readable part of the struct, leaving a sibling result field writable. A callback can replace the array, so subsequent reads must project it again from the group. Grant `preserves SYMBOL` only when the callback keeps the projected storage valid. [Callback examples](../tests/integration/checked_optimizer/host_callbacks.vive)

`--public-prefix vive_` selects concrete public procedures defined in the requested module. To select individual entries or assign other C names, supply `PROCEDURE C_SYMBOL` pairs. `--interface FILE` works with either form. Its JSON lists the source inputs in `sources`. Each entry in `exports` identifies the C declaration, generated files, required providers and contributing checked workers. A worker retains its source coordinates even when Vive eliminates its separate definition. Its symbol describes the generated C before Clang optimizes it.

Use `export-local --interface FILE` to emit definitions with internal linkage to stdout for inclusion in a caller. Each `--from` starts a source group with its own selection, grants and host mapping. [Batch export checks](../bench/foreign/local_exports.py)

## C and Rust exports

Native clients can keep a checked slot store alive across requests or supply a reusable workspace for a copied word input. The generated header and the [host export specification](../spec/SPEC.html#vc-013) describe ownership and disposal.

The C backend uses common checked workers behind service, callable and host wrappers. [Native support](../runtime/README.md). The specialized indexer and table-walk timings are retained in [host results](../bench/host/RESULTS.md) and [ordinary results](../bench/ordinary/RESULTS.md); they are workload-specific historical measurements.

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
[DefraDB build](../../ports/defradb/build_bindings.rs)

A concrete host can supply `--members FILE`. Each line maps a Core field to a Rust
member, for example `Row.label name` or `Row.ready phase is u16 super::Phase::Ready`.
Rust checks the member type and supplies its offset. Unlisted fields use the host
trait and may observe interior state. A single-field root that lends a vector of
records can pass the slice directly. For a record whose projected fields have a
known representation, Rust selects a C worker specialization when its stride and
every observed offset match. This selection folds at Rust compile time. Function sections let the linker discard unused entries.

The standalone builder and the [DefraDB Cargo build](../../ports/defradb/build_bindings.rs)
compile a small target Rust library for `String` and `Vec<String>` access. They use
offsets only when rustc lowers their public pointer and length methods to direct
loads. The Rust binding depends on that library's exact `alloc` types. Keep its
`.rlib` alongside the native archive when distributing these bindings. Compiling
the generated C with the ordinary runtime headers uses Rust getters for these
containers. [DefraDB member declarations](../../ports/defradb/index_order_prefix/members.txt)

The interface lends word slices, bytes, mutable bytes and text directly.
The wrapper maps success-only outputs to `Option`, identical outputs on both exits to a status
tuple, and distinct payloads to `Result`. The native frame initializes only the fields live on
the selected exit. The binding encapsulates unsafe FFI. Consumers can link it as a separate
crate and forbid unsafe Rust in their application.

The opt-in `nativeOwn` target exports the separate experimental owning-host
profile for admitted non-Copy Rust values inside ordinary Vive owners. Its
[build/export guide](../tools/host_owned/README.md) includes the renderer, target
geometry and provider obligations, with a standalone Queue/Pair example.

## Native instructions and module selection


The checked optimizer establishes bounds, aliasing, dependence and refusal
behavior. Its C output uses ordinary loops, memory operations, fused math and
lane permutations. Pass the deployment CPU and optimization flags to Clang.
The native loop report describes size and speed plans. Workload profiles can
supply trip histories, replay widths and growth budgets. Host floating-point
admission and restoration live in [the platform adapter](../runtime/ieee_control.h).

A Core module can declare a `private asm proc` to issue instructions directly.
The checker binds word operands and borrowed byte views, and checks both exits.
The assembler validates the target instructions and register clobbers. Grant
the declaring module with `--trust-asm-module FILE`. The author is responsible
for the memory accesses and register effects inside the block. Reference and
targets without an applicable variant take the refusal exit, which can call
the portable Vive implementation. [Instruction syntax](../spec/SPEC.md#native-assembly)
· [One-word example](../tests/integration/native_assembly/main.vive)

From the repository root, select an implementation for an executable or an entire export graph with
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
