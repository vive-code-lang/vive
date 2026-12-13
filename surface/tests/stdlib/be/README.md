# Big-endian integer fields

[std.be](../../../../core/std/be.vive) shares `Width` and `WriteError`
with [std.le](../le/README.md). To read a field at an offset,
pass a byte subview and a checked width of 1 through 8.

The [test client](client.vive) selects the big-endian entries of a
[shared observer](../wire.vive). A successful read reports zero and the
field value. A successful write reports zero and the width. For a
short view the client reports `1, 0`. A value that cannot fit
reports `1, 1`. Both failures leave the bytes unchanged.

<!-- vive:run -->
```sh
./vive run surface/tests/stdlib/be/client.vive --entry window_read --inputs hex:aa012345ff 1 4 3
```

```json
{"status":"ok","result":[0,74565]}
```

The [AIFF header reader](aiff.vive) uses fixed-width byte accesses.
It accepts AIFF and AIFC headers and returns the payload length from
the header. It does not check that the payload is present.

<!-- vive:run -->
```sh
./vive run surface/tests/stdlib/be/aiff.vive --entry parse --inputs hex:464f524d0000000441494646
```

```json
{"status":"ok","result":{"tag":"Header","payload":[0,0]}}
```

The [DefraDB key codec](keys.vive) reads and writes an unsigned
storage key. It distinguishes a missing prefix from a present
value and its encoded width. See the [storage replay and Rust
adapter](../../algorithms/storage-uvarint/README.md).

## Replay the cases

```sh
python3 surface/tests/stdlib/be/check.py /tmp/vive-be
```

The [runner](check.py) exercises 53 [field cases](cases.json) and
11 [FORM headers](FORM.json) through the source and a relocated bundle.
It checks Reference results, native output slots and the entire backing
buffer with canaries at `-O0` and `-O3`. Choose a fresh output
directory. The observations go in `report.json`.

## Earlier implementation

The [original client, commands and receipts](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/stdlib/be/README.md)
used the draft interface. The results below apply to that revision.

The draft replay passed on Linux x86-64 with a fresh Lean 4.19 Core build.
Clang 18.1.3 and GCC 13.3 each produced 256 passing native observations from
the same 64 field and FORM inputs, both Source call modes, and O0/O3. Each run
also repeated the 128 Reference observations. [Linux build and compiler-specific receipts](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/be-linux-native-replay-20261113.tar.gz)

## DefraDB storage

The [storage client](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/stdlib/be/keys.vive) owns key markers, short encodings and width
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

The [FORM policy](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/stdlib/be/aiff.vive) reads the magic, declared size and kind as big-endian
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
