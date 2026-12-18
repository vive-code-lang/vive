# Exporting Core native workers

Use `nativeC` when your build needs generated C, a header or a Rust binding. For an application with a manifest, start with the [package build guide](../design/packages.md). It handles dependency selection, compilation and linking.

Build the exporter from the repository root with the [pinned Core toolchain](../README.md#try-it). Start each shell block from the repository root. The examples change into `core/`, use Clang and write into a temporary directory. The Rust example also needs Python 3, `ar` and `rustc` 1.82 or later to compile the generated `unsafe extern` block. See the [CPU profiles](../../docs/spec/CPU.md) for target support and [native debugging](../design/debugging.md) for source locations in generated code.

```sh
./dev build nativeC
```

| What your host needs | Entry point |
| --- | --- |
| A process with a Core `main` | [Emit a standalone program](#standalone-programs). |
| A C function over a word buffer | [Export a function with its header](#calling-a-core-procedure-from-c-or-rust). |
| A C function over your own structs | [Map the fields and generate the interface](#generate-the-c-interface-from-a-module). |
| A Rust function borrowing your data | [Build a Rust binding and its archive](#c-and-rust-exports). |
| A C++ owner that can grow in Vive and lend typed data | [Grow a buffer and lend its contents](../design/packages.md#grow-a-buffer-and-lend-its-contents). |
| An implementation selected at runtime | [Export a plugin vtable](../tests/integration/open_interface/README.md). |
| A Vive collection that owns Rust values | [Use the experimental `nativeOwn` exporter](host_owned/README.md). |

## Standalone programs

To build an executable directly, use [`vive build FILE -o PROGRAM`](../../surface/BUILDING.md#build-a-service-with-no-inputs).
The following steps also give you the C source.

The [service example](../examples/service.vive) sends a command over a channel. The receiver submits a transaction and reconciles it if the acknowledgement is lost. Build an executable with observations enabled, then run the reference interpreter with the same input.

<!-- vive:run -->
```sh
cd core
out=$(mktemp -d)
.lake/build/bin/nativeC --observe examples/service.vive > "$out/service.c"
clang -std=c11 -O2 -pthread -DVIVE_OBSERVE=1 -Iruntime \
  "$out/service.c" runtime/runtime.c -o "$out/service"
"$out/service" --lost-ack
.lake/build/bin/nativeC reference examples/service.vive --lost-ack
```

Both JSON observations should have `status` equal to `"ok"`, `channel.received` equal to `[713]` and `transaction.applied` equal to `1`. Reconciliation finds the applied transaction and finishes it. The [native harness](../bench/native/check.py) checks the full observations, including receipts.

For a service that calls a C provider, pass `--trust-foreign-module FILE`
for its declaring module. The generated C includes the
[checked provider declarations](../../proofs/lean/ViveProofs/Renderer/Objects/Providers/Published.lean).
Link the provider’s implementation alongside `runtime/runtime.c`.

`nativeC` checks the linked program and emits the procedures reachable from `main`. The generated service uses the [runtime adapters](../runtime/README.md) for thread launch, publication and transaction settlement. A call transfers a prefix of the caller's rows and machine words. A fork splits both arrays at the same index and joins the children. Self tail calls use a jump, and mutually recursive tails use Clang’s `musttail`.

## Calling a Core procedure from C or Rust

Choose an ASCII C name beginning with `vive_`, such as `vive_ordering`.
Raw C providers must avoid `main` and the [frame runtime](../runtime/runtime.h)
prefix `vv_rt_`. Generated workers and their arithmetic, scan and
disposal helpers share that prefix. A dependency’s private worker numbers do
not affect the caller’s C provider names or public symbols.

This example calls the [index ordering procedure](../bench/defradb-ordering/ordering.vive) with one sort field and one matching index field. The two directions differ, so the procedure returns `2` for a reverse scan. The C return value indicates whether the procedure completed successfully. The output word carries its decision.

<!-- vive:run -->
```sh
cd core
out=$(mktemp -d)
.lake/build/bin/nativeC export-many --interface "$out/api.json" \
  bench/defradb-ordering/ordering.vive "$out" can_be_ordered_by_index vive_ordering
cat > "$out/caller.c" <<'C'
#include "vive_ordering.abi.h"
#include <inttypes.h>
#include <stdio.h>

int main(void) {
    const uint64_t words[] = {1, 1, 1, 42, 0, 42, 1};
    uint64_t result;
    if (!vive_ordering(words, sizeof(words) / sizeof(words[0]), &result)) return 1;
    printf("%" PRIu64 "\n", result);
    return 0;
}
C
clang -std=c11 -O2 -pthread -Iruntime "$out/caller.c" "$out/vive_ordering.c" runtime/runtime.c -o "$out/caller"
"$out/caller"
```

```text
2
```

The caller lends a readable slice for the duration of the call and supplies writable result storage. A zero-length slice may have a null data pointer. The wrapper copies the slice into a private owner so the checked procedure can mutate or grow it. Allocation refusal or a checked error returns `false` and leaves the output untouched. The copy is part of each call's cost.

For a C product or fixed array `T`, use `x:T` for a copy, `x:ref<T>` for a shared pointer, or `edit x:T` for an exclusive pointer. The [packet example](../tests/integration/objects/packets.vive) reads one record and edits another. The wrapper checks alignment, disjointness and field ranges before entering the worker. Once admitted, edits reach the caller even if the worker later refuses. Fresh results publish only on success. Rust value bindings take `&T` and `&mut T` for the two pointer forms.

Each `repr C` field has one member in the generated header. For example,
use `row.field_width` for `width`. Follow the [member naming rules](../../python/README.md#generate-c-for-an-existing-build)
when updating a caller that uses numbered fields.

A scalar `edit pos:word` takes a `uint64_t *` in C and `&mut u64` in Rust. Pass the address even when the procedure leaves the value unchanged. For example, the [bit reader](../std/bit_reader_le.vive) `bits_ones_le` counts low-order ones and consumes the terminating zero. With a byte of 7, position 0 and maximum 3, it returns 3 and advances the position to 4. A maximum of 2 refuses before advancing. Other procedures can edit a slot before refusing. Use `val pos:word` for a private copy.

The word-buffer profile takes an owner in slot zero and starts with the other slots vacant. Both exits return an owner in slot zero and a word in slot one, with the other slots vacant. The wrapper disposes of the returned owner and clears saved scalars. The profile admits reachable heap and word procedures without external capabilities. A nonterminating client can run indefinitely, and allocation failure in host bookkeeping can end the process. The [entry theorem](../Vive/BufferExport.lean) accounts for the represented private copy through its modeled release. Pointer validity and C rendering are trusted.

For a build that consumes a single C translation unit on stdout, use `nativeC export FILE PROCEDURE C_SYMBOL`. A host can also keep a checked slot store across requests or supply a workspace for copied input. Follow the [host export specification](../spec/SPEC.html#vc-013) and the generated header for each profile's disposal rules.

## Generate the C interface from a module

The [inspection procedure](../tests/integration/checked_optimizer/members.vive) reads a row from a borrowed array and calls an imported helper on a nested field. Its [binding](../tests/integration/checked_optimizer/members.c-host) maps logical fields to [C structs](../tests/integration/checked_optimizer/members.h). Clang resolves the member offsets and array strides.

<!-- vive:run -->
```sh
cd core
f=tests/integration/checked_optimizer
out=$(mktemp -d)
.lake/build/bin/nativeC export-many --interface "$out/api.json" "$f/members.vive" "$out" \
  --public-prefix vive_ --c-host "$f/members.c-host"
clang -std=c11 -O2 -Iruntime -I"$f" -c "$out/vive_inspect.c" -o "$out/vive_inspect.o"
```

Include `vive_inspect.abi.h` in the caller and link `vive_inspect.o`. The entry borrows `const struct batch *` arguments. The mapping `borrow Group active` identifies the readable part of the struct and leaves its sibling result field writable. If a callback replaces the array, subsequent reads must project it from the group again. Grant `preserves SYMBOL` only when the callback keeps that storage valid. See the [callback examples](../tests/integration/checked_optimizer/host_callbacks.vive).

Use the record names in scope in the source you export. This example
imports `Payload as Detail` from `member_fields`. Both C and Rust
projections can use `Detail.ready` or `member_fields.Payload.ready`.
The Rust trait calls the associated type `Detail`. Through a linked
export or bundle, Rust also keeps an unambiguous short type name from
the issuer. For example, the [lookup caller](../tests/integration/host_text/results.rs)
uses `values::Reply` with the original worker and the saved bundle.
If a module reexports just `inspect`, both projection files can still
use the names from the module that declares `inspect`. A [saved reexport](../tests/integration/host_views.py)
also retains the original exporting module’s mapping names. The exporting
module's imported and public names take precedence. If it adds a private
`host Row`, you can still use `Row` from the module that declares
`inspect`. If a local procedure takes the private type, a shared C
mapping can use `::Row` for the imported type and `Row` for the private
type, even if the imported module publishes `Row`. For Rust, give
each procedure its own `--members` file. Using
`::Row` for `inspect` also selects the escaped name in its generated trait.

For a nested host type hidden from both files, use its qualified name
in the defining file, such as `rows.deep.Cell.amount`. If an imported or
public name in the exporting file binds that spelling to another record,
use `::rows.deep.Cell.amount` for the hidden field.
Write these names before Rust identifier escaping in both projection files.

- Use `--public-prefix PREFIX` for concrete public procedures defined in the module. To select entries individually, pass `PROCEDURE C_SYMBOL` pairs. The [incremental exporter](native_artifacts.py) removes retired exports for each requested source and prefix. Groups sharing an output directory need distinct C symbols.
- Place `--interface FILE` immediately after `export-many` or `export-local` to request a JSON manifest. Each item in `exports` names its declaration, files, providers and checked workers. For an imported worker, `procedure` is the name declared in its source file. `instance` identifies its checked specialization. A re-export can select that worker under a different name. Read each worker’s `symbol` from the manifest when inspecting generated C. Private names can change across builds. Clang may inline or remove the worker. Source coordinates survive elimination of a separate worker definition.
- `sources` lists the selected files and paths that could change the selection. A dotted name such as `std.bfloat16` always selects the installed library. At the command line, the file argument `std/bfloat16.vive` selects a local file if present and otherwise uses the installed file. The [incremental exporter](native_artifacts.py) tracks that local path, so creating the file updates the export. Unrelated directory changes leave the export cached. See the [CMake and Ninja guide](../../python/README.md#rebuild-on-edits-with-ninja) for tracking these paths in an external build.
- Use `export-local --interface FILE` to emit internal-linkage definitions on stdout for inclusion in a caller. Each `--from` starts a source group with its own selection, grants and mapping. See [batch export checks](../bench/foreign/local_exports.py).
- For static initializers, `nativeC tables FILE` emits each public literal or computed table in declaration order. Each tab-separated row contains the name, unsigned width in bits and checked decimal values.

### Borrow a result on either exit from C

Select `--value-root` for a caller that needs a refusal payload.
In [`lookup_at`](../tests/integration/checked_optimizer/hosts.vive),
success lends a byte window from `src`. Refusal lends a field of `pair`.

<!-- vive:run -->
```sh
cd core
out=$(mktemp -d)
.lake/build/bin/nativeC export-many tests/integration/checked_optimizer/hosts.vive \
  "$out" lookup_at vive_lookup_at --value-root vive_lookup_at
```

Include `vive_lookup_at.h` and link the matching C worker. Read
`out_body` when `ok` is set, or `out_reason` when `refused` is set.
If both flags are clear, there is no payload. Keep the selected lender
alive and unchanged while using the result. [C caller](../tests/integration/checked_optimizer/host_driver.c)

The [`lookup` worker](../tests/integration/host_text/results.vive)
returns a variant for each exit. Only the active snapshot is ready.
On refusal, pass `&item.out_reason` to `vive_denied`, which takes the
value and leaves that snapshot vacant.
A callable with constructible snapshot inputs can also return a C
struct. The [Rust caller](../tests/integration/checked_optimizer/host_driver.rs)
lends a `Snapshot::new(Request::Credit(amount))` to `vive_select::call`.
After the take, `request.get()` returns `None`.

## C and Rust exports

The [point reader](../spec/examples/host.vive) borrows a host object and reads its `value` field. The generated Rust trait lets the caller choose the concrete type and how to read that field. This example implements the trait, links the native archive and calls the worker with a value of 42.

<!-- vive:run -->
```sh
cd core
out=$(mktemp -d)
VIVE_RUST_LIB_DIR="$out" python3 tools/rust_host.py export-many --library points spec/examples/host.vive read_point "$out/reader.rs"
cat > "$out/main.rs" <<'RS'
mod reader;

struct Point { value: u64 }
struct Binding;

impl reader::Host for Binding {
    type Point = Point;
    fn point_value(p: &Point) -> u64 { p.value }
}

fn main() {
    println!("{:?}", reader::evaluate::<Binding>(&Point { value: 42 }));
}
RS
VIVE_RUST_LIB_DIR="$out" python3 tools/rust_host.py rustc --edition=2021 "$out/main.rs" -o "$out/reader"
"$out/reader"
```

```text
Ok(42)
```

The [wrapper](../Vive/Core/Native/BorrowedABI.lean) returns `Result` when refusal has a payload and `Option` otherwise. Even when both exits return the same place, match `Ok(value)` or `Err(value)`. Logical results follow `->` or `!` order and include returned scalars taken by value. Physical frames select vacant formals live on the chosen exit in formal order. The interface can lend word slices, bytes, mutable bytes and text directly. The binding encapsulates unsafe FFI and can live in a separate crate. Use raw Rust identifiers for keywords, as in [`r#type`](../tests/integration/host_text/names.rs).

Rust can lend `&[u64]` to an [`owner` parameter](../tests/integration/host_text/owners.vive).
Each worker that receives it must retain it on both exits. It can read
the length and elements, forward the owner under the same rules, and
edit or drop other owners it creates. The [Lean proof](../../proofs/lean/ViveProofs/ABI/BorrowedOwners.lean)
covers the operand restrictions in the selected worker graph. Runtime
behavior also depends on native lowering and the host.

For several entries, run `python3 tools/rust_host.py export-many SOURCE PROCEDURE MODULE.rs ...`.
Repeat the three arguments for each entry and choose distinct output paths.
The builder checks each source once and links all the modules against one
archive. Set `VIVE_RUST_LIB_DIR` for both commands as above, or pass
`--lib-dir DIR` to `export-many` and `-L DIR` to `rustc`.

For incremental builds, pass the same `--library NAME` and library directory
on each export. The builder checks a source group again when its inputs
change, including imports and member mappings. It recompiles changed C
workers and updates `libNAME.a` with exactly the requested entries.
`export-many` keeps unchanged Rust files in place. Relink the Rust caller
when the archive changes, even if the Rust signatures stay the same.
Omit `--library` to keep independent exports side by side. For one module
on standard output, use `export SOURCE PROCEDURE`.

With `--members`, exports to the same library directory share the
compiled layout probe. Every export still runs the probe with its target
compiler and flags to generate the matching accessors and Rust library.
Track `libvive_NAME_views.rlib` alongside `libNAME.a` when deciding
whether to rebuild the caller. Equal files keep their timestamps.

For Cargo, `nativeC bind-rust FILE OUT_DIR PROCEDURE C_SYMBOL` emits a Rust interface and the matching C worker. Compile that C with `runtime/` headers for Cargo's target and profile. Add `--interface FILE` to get the [same manifest as C exports](#generate-the-c-interface-from-a-module). Use its `sources` for build dependencies, including the Rust member mapping.

For a function, `evaluate` returns the named values in the order written on
the selected exit. In [`exchange`](../tests/integration/checked_optimizer/hosts.vive),
`-> right left ! left right` returns two taken words in different orders.
`evaluate(1, 9, true)` gives `Ok((9, 2))`, and `evaluate(1, 9, false)`
gives `Err((2, 9))`.

The binding's `values` module names copyable inline records and variants.
When a bundle reexports only the function, Rust uses type names from
the file that declares it. The [lookup caller](../tests/integration/host_text/results.rs)
can use `Reply` and `Missing` through either entry.
For a hidden nested type, Rust uses the same qualification rules as
[`vive signature`](../../surface/BUILDING.md#inspect-a-call) in the
defining file. An imported or public name in the exporting file can
refer to a different type. Rust then adds `::` before escaping the name,
just as it does for host types.

Construct an empty record with `Default::default()`. An array wraps its
elements in `Array { data: [...] }`.
Pass a value for `val` or `take`, `&value` for a shared reference and
`&mut value` for an edit. In the [post example](../tests/integration/host_text/post.rs),
the refusal returns the taken request and leaves the updated counter
visible. [Select](../tests/integration/host_text/select.rs) borrows a
typed slice and writes into an exclusive view.

A returned reference or slice borrows its declared lender.
[Detail](../tests/integration/host_text/detail.rs) reads a field, borrows
a suffix and edits a typed view. The field reference remains valid after
the two unrelated containers leave scope.
[Choose](../tests/integration/host_text/choose.rs) returns bytes from
either an array reference or a slice. Keep both lenders live until the
last use of the returned window.
[Cells](../../surface/spec/examples/observations.vive) returns a
subrange of a typed slice. Its records contain a boolean and padding.
The [Rust caller](../tests/integration/checked_optimizer/host_driver.rs)
can write a whole record through the returned `&mut [Cell]` because
each lender already stores `Cell` values.

For `bytes[]`, build each descriptor with `Bytes::new(&data)`
and lend the descriptor slice to `evaluate`. In the
[rows example](../tests/integration/host_text/rows.rs), the returned
suffix points into that slice. `tail[0].as_slice()` borrows the original
octets without copying them.

Pass integers within the declared range. In `checked_code` from the same
file, `evaluate(9, false)` gives `Err(9)`. The Rust parameter type `u8`
can also hold 2, which lies outside `range<4,9>`. That call panics before
any edits because the worker supplied no refusal value.

<!-- vive:run -->
```sh
cd core
f=tests/integration/checked_optimizer
out=$(mktemp -d)
.lake/build/bin/nativeC bind-rust --interface "$out/api.json" \
  --host super::MemberHost --members "$f/members.txt" "$f/members.vive" "$out" inspect vive_inspect
```

- Add `--host super::Binding` before the source path to give the concrete host accessors and layout constants direct symbols. Follow it with `--members FILE` to map fields, for example `Row.label name` or `member_fields.Payload.ready type is u16 super::Phase::Ready`. Write plain names in the map, even for a Rust field named `r#type`. Rust checks types and supplies offsets. For unlisted fields, the [host adapter](../Vive/HostView/Rust/Adapter.lean) calls trait accessors.
- A single-field root lending a vector of records can pass the slice directly. Rust selects a specialized C worker at compile time when the observed stride and offsets match. The linker can discard unused entries through function sections.
- The [standalone builder](rust_host.py) and [DefraDB's Cargo build](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/build_bindings.rs) use a target Rust library for `String` and `Vec<String>` member access. They use offsets when `rustc` lowers public pointer and length methods to direct loads. Distribute the matching `.rlib` with the archive because the binding depends on its exact `alloc` types. Ordinary runtime headers use the Rust getters. See the [member declarations](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/index_order_prefix/members.txt).

## Native instructions and module selection

A private local declared before a branch can receive a fresh record or array
directly from a call in either arm. The compiler can reuse its storage if the
local is vacant and the call succeeds directly into a move. In
[`replace_offset`](../tests/integration/place_values/values.vive), the later
call needs separate storage because refusal must preserve the previous value.

In builds optimized for speed, a whole record in caller storage can
receive a single typed zero initializer when a checked sequence fills an
array and constructs all other fields from zeros. The layout must have
no padding or restricted fields. Other builds keep the field stores to
avoid an extra record on the stack. Array arguments keep their fill loop.
[`reset`](../tests/integration/objects/packets.vive) uses field stores
in every build to preserve the caller’s padding bytes.

An internal worker can initialize the next buffer cell directly if every
call supplies such a zero and the worker appends it unchanged. The same
rule covers fixed arrays and forwarding calls. The capacity check still
precedes the write, and a refused append leaves the input in place.
See [blank_samples and mixed_samples](../tests/integration/objects/storage.vive).

In a standalone service or a program built with `nativeC --observe`,
Vive can request early inlining for a call on fixed storage or an element
slice of known length. When several sites call the same worker, each must
pass a whole fixed view by value. This request stops at the shared worker
and applies only in speed builds. The [natural sort example](../bench/slice-bound-sort/natural-order.vive)
lends three residents, so the C compiler can simplify both run scans.

Pass deployment CPU and optimization flags to Clang. The [optimizer report](optimizer.md#select-a-stage-or-worker) identifies the loop plans Vive selected before Clang compiled their C. The [floating-point adapter](../runtime/ieee_control.h) handles admission and restoration of the host floating environment.

Write `asm fn swap x:word -> y:word` for a leaf that reads
one word and returns another. Each target supplies instructions for
the same signature. You can choose any unrestricted integer type.
For example, an [integer difference](../tests/integration/native_assembly/integers.vive)
reads a signed two-byte input and returns an `i32`. The assembler
operands have their declared widths. Enclose a long input list in
parentheses to continue it across lines, as in the
[example with 18 word inputs](../tests/integration/native_assembly/memory_inputs.vive).
Indent clauses relative to `asm fn`. If several leaves take the same inputs,
give the signature a name.

A literal `(` in an instruction stays in the assembly text, whether
written in a `|` row or an `instructions` block. The next Vive
declaration keeps its own signature and local bindings.

```text
signature TranslateRows(src table:bytes, edit dst:mutbytes, rows count pitch:word)
asm fn translate_bytes:TranslateRows
```

In the [byte lookup module](../std/native/byte_translate.vive), each
`VectorRows` entry generates a kernel and its dispatch case. The three
cell widths share a loop. The annotation `edit` gives the kernel
permission to write through the view. Core checks both exits. The
author remains responsible for the instructions' memory and register
effects. The reference interpreter and targets without a matching
implementation take the refusal exit, where the caller can use a
portable implementation.

For an explicit input and exit list, use `asm proc`. See
[instruction syntax](../spec/SPEC.md#native-assembly) and the
[one-word example](../tests/integration/native_assembly/main.vive).

On AArch64, a compiler macro can name a Linux hardware capability and
the compiler extension needed for the instructions.

```text
target aarch64 __ARM_FEATURE_CRC32.HWCAP_CRC32.crc __AARCH64EL__
```

If the compiler already targets CRC, there is no runtime query.
Otherwise, on little-endian Linux, the generated worker checks
[`HWCAP_CRC32`](https://docs.kernel.org/arch/arm64/elf_hwcaps.html)
through `getauxval` and caches the result. Only the instruction
function enables CRC through `target("crc")` in Clang or
`target("+crc")` in GCC. The process can still run on a CPU without
CRC. On other operating systems the compiler macro decides. Use GCC
or Clang's integrated assembler for the runtime-selected function.

[Select the standard implementations](../design/packages.md#select-a-native-standard-module)
to use CRC or SHA without raising the minimum CPU requirement for
the application. On little-endian AArch64, the IEEE CRC-32 provider
also checks `__ARM_FEATURE_CRYPTO.HWCAP_PMULL.crypto`. With CRC and
PMULL it folds 512-byte blocks, then uses scalar CRC for the tail.
With CRC alone it uses scalar CRC throughout. On Apple platforms
the compiler target must enable both features to select the block
implementation. SHA-1 and SHA-256 test their own capabilities
independently. `VIVE_DISABLE_ASM` still selects the portable code.

On x86-64, `target x86_64 cpu.avx512f cpu.avx512cd` requires both
features at runtime. Each `cpu.NAME` uses the C compiler's
`__builtin_cpu_supports("NAME")`, including in target clones. For an
alternative with explicit clobbers, Vive also enables those features on a
private C function so the compiler accepts registers such as `k1`. The
runtime tests run before entering that function. The C compiler must
recognize the names in both contexts. Declare every requirement explicitly.
For example,
use `cpu.avx cpu.fma` for VEX-encoded FMA because some runtimes report FMA
without checking whether the OS saves AVX state. Build the surrounding code
for the minimum supported CPU so the fallback can run there.

Pass a CPU feature with hyphens as a complete flag. In the body of
`asm fragment Probe(feature)`, write `target x86_64 feature`. Call
`expand Probe(cpu.x86-64-v3)` inside the assembly declaration.

Use `instructions` to write a block of native instructions. Indent its
rows past the header. A source comment at the header's indentation
or farther left keeps the block open. Within an instruction, `#`,
`//` and `/* ... */` belong to the assembler. Registers, braces and vertical bars use their
assembly spelling, including `%rax` and `{%k1}` on x86-64 or
`ld1 {v0.2d}, [%[address]]` on AArch64. Vive quotes braces according
to the current `target`. A row beginning with `|` supplies its own GNU
template verbatim. Named operands like
`%[slot]`, modifiers like `%k[slot]` and unique labels using `%=` pass
through to the host compiler. Start the next target or shared fragment
at the header's indentation. A `clobber` list can name a register
family. The upper endpoint is excluded, so `k[1..3]` declares `k1`
and `k2`. Include registers written through aliases. For example, on
AArch64, `mov w14, #0` writes `x14` and `ldp q0, q1, [x9], #32`
writes `v0`, `v1` and `x9`. See [the rounding loop](../std/native/f32_integral_rows.vive)
and [a read-only slice](../tests/integration/native_assembly/segments.vive).

To advance a pointer or count in a loop, name the inputs you change.
After checking that at least eight bytes remain, this target can
advance its private cursor by eight and reduce the remaining count.

```text
  target x86_64
  operand scratch dst dst_len
  instructions
    addq $8, %[dst]
    subq $8, %[dst_len]
```

The host compiler chooses separate registers for those copies. Changes
to them end with the instruction block. The caller keeps its original
view, including its access rights and length. For a read-only integer,
use `operand rm delta` if every instruction that reads `%[delta]`
accepts either a register or a memory operand. Both choices apply
only to the current target. The [worked example](../tests/integration/native_assembly/memory_inputs.vive)
uses both modes with equal input values.

Name a fixed register if the instruction requires one. A marked
operand reads the spelling in that block's header. For example, the two
halves of a row can accumulate into separate registers.

```text
  clobber rax k1 k2
  instructions low high:!%zmm[0..2]
    vaddps (%rax), @low, @low{%k1}
    vaddps 64(%rax), @high, @high{%k2}
```

Here `@low` expands to `%zmm0` and `@high` to `%zmm1`. The `!`
also declares both registers as clobbers. A range must match its role
count exactly. With `instructions .. low high:!%zmm[0..2]` you can write the first row as
`vaddps (%rax), low, low{%k1}`. Specify a single
register as `sum:%xmm0` or `sum:v0.4s` for the chosen target. Address
expressions and brace suffixes accept a marked role as a complete component.
For example, with `instructions .. src:%rax x:%zmm0 mask:%k1`, the row
`vmovdqu32 (@src), x{@mask}{z}` uses `(%rax), %zmm0{%k1}{z}`.
In both kinds of header, write the `@` inside the address and mask.

The host compiler must accept the clobber spelling. For example, on Arm
`value:!v1.4s` declares `v1`, which also covers a write through `q1`.
To share the register number across both spellings in an assembly
fragment, use a parameter such as `reg=1` and write `value:!v{reg}.4s`
and `q{reg}`. The reader does not look for other register writes.
On MIPS, `value:!$f0` keeps the leading `$` in the operand and clobber.
Unmarked roles still need the usual clobbers when they are written.

Include implicit register writes in the clobber list. For example,
on x86-64 `vzeroupper` clears the upper lanes of all 16 legacy
vector registers. If the compiler inlines your instructions, a caller
may have live data in those lanes. Let the host compiler manage that
transition unless the instruction sequence needs it. See the
[SHA-256 provider](../std/native/sha256.vive) for an explicit transition
with the full clobber list.

In a declaration family, static expansion or fragment, begin an assembly
line with `|>` to substitute braced parameters. For example,
`|> movq ${width}, %[result]` with `width` bound to `16` supplies the
x86 immediate `$16`. Bind a nonnegative integer or a bare identifier.
For a negative immediate, write the minus sign in the instruction, as in
`$-{width}`. Bare words on the line remain literal. Ordinary `|` lines
preserve all assembly text.
Review the expanded instructions and clobbers for every granted variant.

LF and CRLF both end an instruction row. The C emitter preserves
literal question marks, quotes and backslashes in the GNU template.

Use `static if` at the same indentation as `target` in an `asm fn` or
`asm proc` to choose target clauses. To share a selection, put it in
an `asm fragment` and call it with `expand` inside assembly.
A `static for` repeats its indented body over a range, literal list
or named table in order. A fragment parameter can supply the list or name. A literal `Divisors` in an imported
fragment selects its own file’s table. Passing `Divisors` as an argument
selects your file’s table, including in nested selectors. Both `expand WideLane(16, Divisors)`
and `expand WideLane(16, [4 2])` supply rows to the same
`static for part, divisor in steps` in the [lane example](../tests/integration/native_assembly/lanes.vive).
A true `static if` includes its body. A false condition selects the
optional `static else` at the same margin. Write `static name := expression`
to bind a constant for the following siblings. Nested selectors can use
enclosing bindings. To select individual instructions, put the directives
inside `instructions`. Each block has its own scope. To split a condition,
constant initializer or range bound across lines, enclose it in parentheses.
Indent the body relative to the line that starts the selector.

```text
asm fragment ReadCell(index)
  static offset := index * 8
  instructions
    movq {offset}(%[src]), %[result]
```

For example, the [snapshot](../tests/integration/native_assembly/memory_inputs.vive)
uses an input for each word before it overwrites the source. Its x86-64
addition loop is part of the assembly declaration itself.

```text
instructions
  xorq %[sum], %[sum]
  static for i in ..18
    addq %[v{i}], %[sum]
```

In a selected instruction row, `{name}` interpolates a
bound parameter, loop variable or local constant. Register roles, named
operands and unbound machine decorations such as `{z}` keep their assembly
spelling. An `asm fragment` can supply these rows to its caller's
`instructions` block. An embedded `#` belongs to the instruction, so
`str q0, [x9, #(16*{i})]` expands the bound offset on AArch64.
An ordinary `|` row skips interpolation. Selection runs before
nested `expand` calls, so each call sees the selected bindings and skipped
branches insert nothing. A declaration generated by a family or a
file-level `static for` can use its enclosing bindings inside each block.
When an assembly fragment inserts `..body`, selectors
in the supplied block use the caller’s bindings. Diagnostics refer to
the authored row and column.

To generate a constant table, emit one `.byte`, `.short`, `.long` or
`.quad` per entry. Consecutive decimal entries of one width share an
assembler directive in the generated C. This keeps the host compiler's
inlining estimate from counting each entry as an instruction. A label,
expression or change of width starts a new group. In the [transpose
module](../std/native/transpose.vive), `SquareMask` uses this form.
`PlaneMasks` uses the GNU assembler’s `.rept` to generate each
column. `ExchangePass` defines an assembler macro for the current
lane width, inserts the caller’s register pairs with `..body` and
removes the macro with `.purgem` before the next pass.
Both fragments suffix their assembler names with `%=` so the
[caller](../tests/integration/native_assembly/exchange.vive) can keep
its own macros and symbols in scope.

Supply a nonempty block under `expand` exactly when the selected
fragment emits `..body`. A static condition may omit that line.
You can call another fragment inside the block. In the
[lane example](../tests/integration/native_assembly/lanes.vive),
`expand IncludeBits width` passes the value of the parameter `width`.
The fragment uses `|> orq ${bits}, %[width]` to insert that value as
an immediate. `%[width]` still names the output operand. The example
sets bit 2 of the value 8 and returns 12 on that path.

To vary the clobber list, pass a fragment name as a family argument.
The name keeps its binding in the file that supplied it, even when
a private helper forwards it and binds a `static` operand.
The [lane example](../tests/integration/native_assembly/lanes.vive) uses
`expand registers()` after the target. A fragment containing `clobber`
adds no registers. A line such as `clobber k1 xmm15` adds both.
This keeps unused registers available to the host compiler.

Select a module with `--use-module FROM TO` and grant the declaring module with `--trust-asm-module FILE`. DefraDB’s UUIDv5 worker selects the [native SHA-1 adapter](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/sha1/native_block.vive). The adapter imports the [instruction module](../std/native/sha1.vive), so the grant names that module.

The [floating-point conversion provider](../std/native/float_to_int.vive)
requires both `--trust-asm-module` and `--trust-foreign-module`. Its public
functions return integer bits in words. A signed 32-bit result is sign
extended. Selected machine instructions determine the result and status
flags for overflow and NaN. For example, the Clang conversion on i386
can raise invalid on a representable unsigned word. Rounded conversions
use the host floating-point environment. Some Arm soft-float libraries
retain nearest rounding after a change of mode. With assembly disabled,
the checked fallback refuses an out-of-range result.
The [conversion example](../tests/integration/native_assembly/conversions.vive)
calls `native_f64_trunc_u64` and `native_f64_rint_i64`. Use these functions
in place of the draft `I386Unsigned` and `X87Rint` fragments. Each i386
worker restores its stack and returns both halves of the result.

In the [byte reversal example](../tests/integration/native_assembly/main.vive), the entry and its assembly helper share one file. Grant it when exporting the C worker.

<!-- vive:run -->
```sh
cd core
out=$(mktemp -d)
source=tests/integration/native_assembly/main.vive
.lake/build/bin/nativeC export "$source" main vive_reverse_bytes \
  --trust-asm-module "$source" > "$out/reverse.c"
clang -O3 -Iruntime -c "$out/reverse.c" -o "$out/reverse.o"
```

These flags work with `export-many` and apply per source group in `export-local`. A native library declared with `extern c` uses its own `--trust-foreign-module FILE` grant.

For a [native allocation loan](../design/packages.md#borrow-a-native-allocation),
pass `--trust-region-module FILE` for the file that declares it. Grant any
reachable C allocator or disposer separately with `--trust-foreign-module`.
