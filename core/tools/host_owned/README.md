# Experimental owning Rust export

This guide describes the active experimental exporter and renderer. Linked qualification reports record their own frozen cases and revisions.

`nativeOwn` exports admitted native owners containing opaque Rust values. The
ordinary Vive library still implements Queue, Pair, Vector or another checked
algorithm. Rust retains each T directly in native storage and receives ownership
back according to each declared outcome. There is no arena, per-value Box or
manual Rust field-layout cast. This is a separate experimental admission path
from `nativeC` word/view exports and `nativeRust` borrowed host exports.

The package contains one C unit per method. Each calls the shared Core worker emitter with the owning layout. When a method needs saved bank state, the generated package also includes its runtime unit.

From `core/`, build the opt-in target with the pinned Lean toolchain:

```sh
lake build nativeOwn
lake exe nativeOwn SOURCE API HOST_METADATA OUTPUT
```

The four arguments are the root `.vive` source, API selection, trusted host
metadata and output directory. API `type NAME PROC SLOT` selects an owner from a
checked formal. `method OWNER NAME PROC RECEIVER` selects a procedure and either
its receiver slot or `-` for an associated function. See the independent Queue
and Pair [source/config](../../examples/host_owned/owners.api).

The owning profile rejects reachable floating arithmetic and numeric conversions,
including operations in helpers, because its outcomes do not return all incoming
custody when the caller's floating environment is unsupported. Bit-only floating
operations remain admitted; uncalled procedures do not affect admission.

Each metadata row is
`VIVE_TYPE CANONICAL_DECLARING_FILE RUST_TYPE SIZE ALIGNMENT DROP_SYMBOL`.
The declaring path is the canonical file containing `opaque VIVE_TYPE`; an
importing module does not acquire authority to rebind it. Size/alignment come
from the same target-built Rust provider artifact used by the final host link.
Neither hand-written Rust field geometry nor executing a build-host probe is
an acceptable substitute for target geometry.

The exporter writes one C unit per method and native-owner disposer, a
`geometry.c` probe, and `manifest.json`. Compile/run geometry.c on the supported
target to obtain native-control/word/loan geometry. Render the Rust wrapper with
the explicit trusted [provider assertion](PROVIDER.md):

```sh
python3 tools/host_owned/render_rust.py --thread-neutral-provider \
  OUTPUT/manifest.json OUTPUT/geometry.txt OUTPUT/api.rs
```

The renderer reads the exporter's manifest directly. No historical helper or
additional JSON fields are required. The flag asserts thread-neutral allocation
and drop behavior; it does not grant Send to arbitrary host values. Rust's
transitive T bounds determine Send and every generated control remains !Sync.
Typed methods call hidden typed entries; raw status0 remains a distinct
no-transfer result. Both entry heads share worker and outcome writeback.

## Rust item names

The Rust binding preserves ordinary calls such as `Queue::new` and accepts Rust
keywords through raw identifiers such as `r#match`. The five spellings `_`,
`crate`, `self`, `Self` and `super`, and every name beginning with `ViveEsc_`,
use `ViveEsc_` followed by their decimal character values separated by
underscores. For example, the Rust spelling for a Vive owner named `Self` is
`ViveEsc_83_101_108_102`. [Rust identifiers](https://doc.rust-lang.org/reference/identifiers.html)

The generated result enum, byte descriptor and slot module start with `Call`,
`__ViveBytes` and `slots`. Each gains trailing underscores until it has a free
name among the projected owners. With an owner named `Call` and a method named
`match`, Rust calls `Call::r#match` and reads the outcome through `Call_`.
The manifest's C symbols, provider type paths and geometry keys retain their
original spellings.

## Standalone Queue and Pair example

This recipe uses a new example Value type containing String and Vec. Its provider
owns allocation/drop, while all container algorithms remain the ordinary Vive
source. Commands below target the current x86_64 Linux little-endian ELF profile;
they are not a cross-target geometry or ABI guarantee. Use one Rust/C target
and provider artifact for the entire build. The maintained recipe passes ordinary
and generated-C ASan/UBSan builds on that target; Rust hosts and providers were
compiled without sanitizer instrumentation.

```sh
out=$(mktemp -d)
mkdir "$out/provider"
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
lake exe nativeOwn examples/host_owned/owners.vive \
  examples/host_owned/owners.api "$out/host-metadata.txt" "$out/native"
cc -std=c11 -O2 -Iruntime "$out/native/geometry.c" -o "$out/geometry"
"$out/geometry" > "$out/native/geometry.txt"
python3 tools/host_owned/render_rust.py --thread-neutral-provider \
  "$out/native/manifest.json" "$out/native/geometry.txt" "$out/api.rs"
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
```

`main.rs` exercises a resident loan, Rust Vec/Option moves, empty-queue refusal
and Pair's partial failure. Pair preparation allocates its backing before either
input is detached. Pair fill may already consume/transfer its first input on Err;
the actual checked Err returns only the second input. It is not an atomic
two-input constructor. Growth refusal in the Queue API returns its original T.

An application supplies its own type, geometry section/drop shim and metadata.
For example, binding `crate::doc::Doc` requires generation against that actual
owning crate and its provider object. The example provider cannot establish that
nominal identity merely because its layout is equal. See [PROVIDER.md](PROVIDER.md)
for target, initialization, loan, panic, Send and raw/typed obligations. Native
rendering and the provider remain trusted. This entry adds no Surface connector,
general Rust-value equivalence or performance claim.
