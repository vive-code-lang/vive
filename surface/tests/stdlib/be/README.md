# Big-endian integer fields

[std.be](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/std/be.vive) reads and writes an unsigned word in one through
eight bytes. Vendor the import-free module at `std/be.vive` under the entry
directory. A call reads or writes the leading field, so a caller can select an
offset by lending an existing checked half-open window. Reads accept leading
zeros. Writes pad with zeros and refuse a value that needs more bytes.

```vive
module wire;
import std.be as be;
pub field(view input:Bytes)->Result[be.Word,be.Error] {
    return be.read(input,be.Width(3));
}
```

A short view returns `Err(0)`. A write to a sufficiently long view that cannot
represent its value returns `Err(1)`. Both preserve all bytes. Supplying width
zero or nine, or forming an invalid window, traps before the call and preserves
the caller’s result sentinel. The [contract and field inputs](CONTRACT.md) were
frozen at `cb4a7e567`. On Darwin, both ordinary Source call modes passed 106
Reference and 212 native O0/O3 observations. The inputs include every width,
wide words with high bits set, noncanonical padding, short prefixes and invalid
windows.

With the Core tools built, run the field and FORM cases against the current
compiler and library checkout. The command vendors the selected sources in a
temporary directory and removes its native products on exit.

```sh
python3 surface/tests/stdlib/be/check.py
```

The same command passed on Linux x86-64 with a fresh Lean 4.19 Core build.
Clang 18.1.3 and GCC 13.3 each produced 256 passing native observations from
the same 64 field and FORM inputs, both Source call modes, and O0/O3. Each run
also repeated the 128 Reference observations. [Linux build and compiler-specific receipts](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/be-linux-native-replay-20261113.tar.gz)

## DefraDB storage

The [storage client](keys.vive) owns key markers, short encodings and width
selection. It gives each long payload to `std.be`. Its writer propagates a
recoverable field error. Its Rust caller lends the original initialized Vec
suffix and checks the selected complete-width outcome. The starting standalone
codec, stock Rust and Core comparisons are recorded in the
[storage writer qualification](../../algorithms/storage-uvarint/writer/README.md).

Each of the two module-based routes passed 26 tests in the actual pinned Rust
storage crate and the 22 standalone reader and 57 writer inputs in Reference
and native code. A first draft tried to represent an impossible success width
with a constant zero and was rejected by Surface. The public writer explicitly
returns the field’s error. Replay with

```sh
./benchmarks/bench inputs defradb
python3 surface/tests/algorithms/storage-uvarint/host.py /path/to/defradb.rs inline --be
```

## FFmpeg AIFF

The [FORM policy](aiff.vive) reads the magic, declared size and kind as big-endian
32-bit fields. It accepts AIFF and AIFF-C, requires a declared size of at least
four, and reports how many declared bytes follow the kind. Eleven independent
headers passed in both call modes via Reference and Clang O0/O3.

The [checked AIFF demuxer](https://github.com/vive-code-lang/vive/blob/e14a1edf678e2342fc93dfb5c19f37f14ded74a7/ports/ffmpeg/aiff/stream.c) called the
Surface FORM function in place of its existing Core leaf. Six audio files ran through file and pipe inputs, with and
without generated timestamps. The two Surface tools and original Core tool
matched the fresh pinned FFprobe’s stream, packet and format JSON in all 72
observations. The two Surface leaves recorded 48 accepted headers. Three
complete invalid headers reached each Surface leaf and returned ordinary
rejection; three truncated headers were rejected by the caller before dispatch.
The checked AIFF port was the substituted application. Stock FFprobe remained
the independent reference.

[Raw receipts, both vendored clients and saved reader](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/surface-stdlib-be-20261113.tar.gz)
include all generated Core and native outputs and complete application results.
No performance clock was taken.

```sh
python3 scripts/artifacts.py restore surface-stdlib-be --from release
packet=.research-cache/evidence/pattern-in-scope/surface-stdlib-be-20261113
python3 -O "$packet/saved.py" "$packet"
```
