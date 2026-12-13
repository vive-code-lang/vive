# Generic host text comparison

The [indented procedure](equal.vive) reads two string fields from a Rust record and returns 1 for equal bytes or 0 for different bytes. The generated Rust binding borrows both fields for the call. The C worker checks their lengths and selects a comparison by byte count. Embedded NULs are ordinary bytes. For instance, the strings `"a\0b"` and `"a\0c"` differ at their third byte.

## Run the check

From the repository root, use the [Core toolchain](../../../README.md#try-it), Python 3.11+, Clang, `ar` and `rustc`. Build the exporter and run the [fixture](check.py).

```sh
./dev build nativeC
(
  set -e
  libs=$(mktemp -d)
  trap 'rm -rf "$libs"' EXIT
  VIVE_RUST_LIB_DIR="$libs" python3 core/tests/integration/host_text/check.py
)
```

The [Rust host driver](../../../tools/rust_host.py) compiles C workers into static archives and links them to the Rust clients. `VIVE_RUST_LIB_DIR` directs the archives to scratch space. The runner removes its temporary Rust modules and binaries. Success prints `Generic host text policies and Rust name resolution passed.` Run `./dev check host` for the surrounding host integration suite.

## What the clients compare

The [word-slice client](owners.rs) lends both populated and empty slices.
The [worker](owners.vive) passes the slice and a local word owner to the
same helper. Exporting `overwrite` fails because it passes the slice as
the helper's writable destination.

The [equality client](driver.rs) uses Rust's complete byte-slice equality as the expected result for 4,490 input pairs. It runs every pair with the default `Host::INLINE_TEXT = false` and with the constant set to `true`, for 8,980 observations. Both settings call the same [native comparison](../../../runtime/host_text.h). Inputs cover lengths 0–40 and the boundaries around 64, 128 and 256 bytes, unequal lengths in both orders, a mismatch or NUL at each position, and multibyte UTF-8 across the 16-byte boundary.

The host record is named `INLINE_TEXT`, which is also the name of the generated trait constant. To avoid the collision, the [binding generator](../../../Vive/HostView/Rust.lean) escapes the Rust associated type. The [second client](record_driver.rs) uses the same escaped name for a [record with a single word](record.vive), whose binding omits the constant. The two clients check that adding a text comparison preserves the associated type and ordinary accessor spellings.

In the [accessor example](names.vive), both `A_b.c` and `A.b_c` would produce the method name `a_b_c`. The [Rust caller](names.rs) gives each escaped accessor a different calculation and reads their difference from `values::r#abstract`. Its `r#type` field and the record itself use Rust keywords. See the [host export contract](../../../spec/SPEC.md#vc-013) for the generated names and caller obligations.

The [lookup worker](results.vive) returns an exposed variant on each exit.
The [Rust caller](results.rs) reads a nested fixed array and distinguishes
an empty success, a pair with different integer widths and a refusal.
It runs unchanged against a bundle reexporting only `lookup`.
The [C caller](../checked_optimizer/host_driver.c) passes a returned
refusal snapshot to `denied`. The [Rust value companion](../checked_optimizer/host_driver.rs)
reads both variants. A second companion uses a bundle exporting only `select`.
Its caller still names `Request` and `Amount` and checks that
`select` cannot take the same request twice.
The binding also rejects a result containing a nested opaque field.

In the [input workers](inputs.vive), [post](post.rs) returns a taken
request on both exits while editing a counter and changing a private
copy of the quote. [Select](select.rs) checks nested integer bounds in
the active request and the whole borrowed slice. The worker can overwrite
an out-of-range view element without reading it. A sealed variant can be
a readable result but callers cannot construct it as a worker input.

[Detail](detail.rs) returns a reference and two slices with independent
lifetimes. It checks pointer identity, edits through the returned view
and empty results. Compiling its `escape` case must fail because a local
vector cannot outlive the returned slice.

[Choose](choose.rs) borrows a byte window from either a fixed array
reference or a slice. Rust checks the lifetime of both possible lenders
even when the caller passes a constant selector.

[Rows](rows.rs) lends a table of borrowed byte slices. The returned
suffix keeps the original descriptor and payload addresses. Rust
rejects a descriptor that would outlive its backing vector.

The [C](../checked_optimizer/host_driver.c) and
[Rust](../checked_optimizer/host_driver.rs) callers borrow a subrange
of padded records with boolean fields. A possible byte lender in
[`mixed`](inputs.vive) prevents exposing its result as Rust booleans.
For [`skip`](../../../../surface/spec/examples/observations.vive),
the Rust caller checks that an invalid cut returns the original byte
slice and a valid cut returns the suffix, both in the input storage.
In the same file, `tagged` lends the packet on success and the expected
two-byte tag on refusal. The caller uses each result after the unrelated
input leaves scope.
[`byte_split_mut`](../../../std/byte_views.vive) returns two mutable slices.
The Rust caller writes through both, checks the original bytes at every split
point and verifies refusal past the end.
