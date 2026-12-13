# Experimental owning Rust export

Use `nativeOwn` when a Core container needs to take ownership of a Rust value.
For example, a Rust caller can push a value containing a `String` and a `Vec`
into a Core queue, borrow it at the front, then pop it back into Rust. The
[deque](../../std/owned_deque.vive) handles the queue operations. The
[provider](PROVIDER.md) supplies the element's layout, allocator and destructor.
The queue stores each element directly in its backing allocation. For a call
that only needs a borrowed slice, see the [native export guide](../native.md).

## Standalone Queue and Pair example

Run this block from `core/` on x86-64 Linux. You need the
[pinned Lean toolchain](../../lean-toolchain) with `lake` on your path, Python
3.11+, Rust with edition 2024 support, a C11 compiler (`cc`), `ar` and
`objcopy`. The recipe reads two little-endian 64-bit values from the Rust
provider's ELF object and runs a C probe on the same target. Set both
compilers to build for this machine.

```sh
(
  set -eu
  lake build nativeOwn
  out=$(mktemp -d)
  trap 'rm -rf "$out"' EXIT
  mkdir "$out/provider"

  # Read the size and alignment of Value from the provider being linked.
  rustc --edition=2024 -O --crate-name host_owned_example --crate-type rlib \
    --emit=obj,link examples/host_owned/provider.rs --out-dir "$out/provider"
  objcopy --dump-section .vive_host_geometry="$out/host-geometry.bin" \
    "$out/provider/host_owned_example.o"
  python3 - "$out/host-geometry.bin" "$out/host-metadata.txt" <<'PY'
from pathlib import Path
import struct
import sys

size, alignment = struct.unpack("<QQ", Path(sys.argv[1]).read_bytes())
source = Path("examples/host_owned/owners.vive").resolve()
Path(sys.argv[2]).write_text(
    f"HostValue {source} host_owned_example::Value {size} {alignment} vive_example_drop_value\n"
)
PY

  # Generate the workers and measure the layout of their control objects.
  .lake/build/bin/nativeOwn examples/host_owned/owners.vive \
    examples/host_owned/owners.api "$out/host-metadata.txt" "$out/native"
  cc -std=c11 -O2 -Iruntime "$out/native/geometry.c" -o "$out/geometry"
  "$out/geometry" > "$out/native/geometry.txt"
  python3 tools/host_owned/render_rust.py --thread-neutral-provider \
    "$out/native/manifest.json" "$out/native/geometry.txt" "$out/api.rs"

  # Link the generated bindings, workers and original provider into the caller.
  for source in "$out/native/"*.c; do
    case "$source" in */geometry.c) continue ;; esac
    cc -std=c11 -O2 -Iruntime -c "$source" -o "${source%.c}.o"
  done
  ar rcs "$out/native/libvive_host_owned.a" "$out/native/"*.o
  VIVE_HOST_OWNED_API="$out/api.rs" rustc --edition=2024 -O \
    --extern host_owned_example="$out/provider/libhost_owned_example.rlib" \
    examples/host_owned/main.rs -L "native=$out/native" -l static=vive_host_owned \
    -o "$out/example"
  "$out/example"
)
```

The [Rust caller](../../examples/host_owned/main.rs) checks the value behind a
loan, moves the queue through a `Vec<Option<_>>`, pops the value and checks
refusal on an empty queue. It also fills a `Pair` twice and checks which value
the second call returns. After checking the destructor count, it prints
`queue and independent Pair completed; five values dropped`.

## Select the Rust methods

The [exporter](../../HostOwnMain.lean) takes four arguments in order,
`nativeOwn SOURCE API HOST_METADATA OUTPUT`. Use a fresh output directory for
each package. Use the public procedure names in `SOURCE`, including any
aliases it reexports. In `HOST_METADATA`, name the opaque type and its exact
declaring file even when `SOURCE` imports that type under an alias. Each
`type` in `API` names the owning type of a procedure's formal slot. Each
`method` names the procedure and its receiver slot. These lines from
[owners.api](../../examples/host_owned/owners.api) select a constructor and a
push method.

```text
type Value queue_push item
type Queue queue_new queue
method Queue new queue_new -
method Queue push queue_push queue
```

`Value` aliases the provider's Rust type. `Queue` is a generated owner of the
Core deque. The [procedure declarations](../../examples/host_owned/owners.vive)
determine how the renderer passes the receiver and which values appear in each
result tuple. Several methods may select the same procedure. Each selects
its own receiver, so a method returning a loan must still select the receiver
that backs it.

| Receiver in the selected procedure | Rust method |
| --- | --- |
| `-` in the API selection | Associated function, such as `Queue::new(1)`. |
| Shared reference to the owner | `&self`. A returned loan such as `queue.front()` borrows this receiver. |
| Live owner returned on both exits | `&mut self`. The wrapper writes the owner back in place on success and refusal. |
| Live owner consumed on at least one exit | `self`. An exit that retains the receiver returns it in the tuple. |

In `item?:HostValue`, `?` marks an empty slot on entry. At the end of a
`call`, `?` returns through the enclosing procedure’s `err` exit if the
callee refuses. The Pair routines use `else` where they must repack the
container before returning.

Read `ok` and `err` in the declaration separately. For `queue_push`, `ok queue
err queue item` gives `Call::Success(())` or `Call::Refused((item,))` and
leaves the caller holding the queue. For [pair_fill](../../examples/host_owned/pair.vive),
`err pair second` returns the second input. If the first cell was occupied,
the worker drops the incoming first value. If only the second cell was
occupied, the worker has already inserted the first value. This is why the
caller checks the returned tuple before deciding what to retry. See
[entry outcomes](PROVIDER.md#entry-outcomes) for the raw ABI and the
[slot API](PROVIDER.md#call-with-reusable-slots) for caller-owned storage.

A `reachable foreign leaf` refusal names the source procedure, even when
a generic helper calls it. For C providers, see the
[ordinary native export and its trust grants](../native.md).

## Bind a provider

In `HOST_METADATA`, supply one whitespace-separated row per opaque host type.

```text
VIVE_TYPE CANONICAL_DECLARING_FILE RUST_TYPE SIZE ALIGNMENT DROP_SYMBOL
```

Use the canonical path of the file containing `opaque VIVE_TYPE`, even when
`SOURCE` imports it. Get the size and alignment from the provider for the
final Rust target. A different type with the same size and alignment can have
different valid values and drop behavior. Export the allocation and drop
symbols in the [provider contract](PROVIDER.md#allocation-and-disposal).
Review its [thread requirements](PROVIDER.md#thread-transfer) before passing
`--thread-neutral-provider` to the renderer.

| Artifact | What to do with it |
| --- | --- |
| `manifest.json` | Inspect `methods[].slots` for entry, success and refusal occupancy, and `loan_from` for a loan's receiver. The renderer reads the method symbols and argument plan here. |
| `geometry.c`, `own_layout.h` | Compile the probe with the target C compiler. Run it on the target and pass its output to the renderer. This measures the generated container layouts after binding the Rust element. |
| Method units, `own_drop.c`, optional `frame-runtime.c` | Compile with `runtime/` on the include path and link every unit in the caller. The geometry probe has its own `main` and stays out of the archive. |
| `api.rs` from [render_rust.py](render_rust.py) | Include it in a Rust module. The generated assertions check both the provider type and the native layouts when compiling the host. |

## Rust item names

Ordinary names remain callable as `Queue::new`. Use a raw identifier for a
keyword method such as `r#match`. The five spellings `_`, `crate`, `self`,
`Self` and `super`, and every name beginning with `ViveEsc_`, become
`ViveEsc_` followed by decimal character values separated by underscores.
For example, `Self` becomes `ViveEsc_83_101_108_102`.
[Rust identifiers](https://doc.rust-lang.org/reference/identifiers.html)

The result enum `Call`, byte descriptor `__ViveBytes` and module `slots`
each gain trailing underscores until the name is free. For a generated owner
named `Call` with a method named `match`, the caller invokes
`Call::r#match` and matches its result using `Call_`. The manifest records
the C symbols, provider paths and geometry keys. To exercise collisions after
building `nativeOwn`, run both checks from `core/`.

```sh
python3 examples/host_owned/check_names.py
python3 examples/host_owned/check_rust_names.py
```

The first loads the generated C library and calls each colliding method. The
second compiles Rust callers that use keyword and shadowed names. Each exits
zero on success. [Core host admission](../../spec/SPEC.md#vc-013) ·
[API selection](../../Vive/Core/Native/HostOwning/Admission.lean) ·
[Entry generation](../../Vive/Core/HostOwnedExport.lean)
