# Writing canonical ascending storage keys

The [Surface writer](source.vive) selects the shortest canonical encoding for
each DefraDB storage key. It takes a mutable span, checks a window of the exact
required width, then fills the bytes from right to left. The caller can supply
a larger buffer or a window inside a buffer. A short window refuses before
its first write. At values 239, 240, 2,287 and 2,288 the encodings are
`EF`, `F0 00`, `F7 FF` and `F9 08 F0`.

The [Rust adapter](append.rs) asks Surface for the exact width, resizes the
caller’s Vec, and lends its initialized suffix to the generated mutable
binding. Bytes before the suffix remain in place. The host tests exercise both
a series of keys within a resident allocation and a one-byte key when the Vec
has exactly one spare byte. After decoding, the returned slices point into the
same buffer. Adjacent signed keys and document short IDs use the pinned Rust
storage callers. The maintained DefraDB port still selects its Core writer.

[Independent wire cases](cases.json) were frozen at `eb80fc83a`. Nineteen
values run at exact capacity, with spare bytes, and one byte short. Six
additional window cases test interior writes and invalid ranges. Both normal
call modes passed the resulting 126 Reference and 252 Clang O0/O3 observations
on Darwin arm64. These counts cover correctness. No runtime clock was taken.

Run the actual Rust storage crate with a checkout containing its pinned revision:

```sh
./benchmarks/bench inputs defradb
python3 surface/tests/algorithms/storage-uvarint/host.py /path/to/defradb.rs inline --writer
```

The four choices are stock Rust, the existing Core reader/writer, and Surface
inline or shared. Each passed the same 26 tests on Rust 1.99.1. The three
existing port tests sweep all compact encodings and exercise canonical signed
and unsigned order. Eleven key utility and nine document-index tests run from
upstream. The other three tests cover zero-copy suffixes, canonicalizing a
redundant encoding, and a complete append/read sequence in one Vec.

[Raw commands, exact outputs and saved reader](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/storage-key-writer-20261113.tar.gz)
include the frozen inputs, both checked Source products and actual Cargo output.

```sh
python3 scripts/artifacts.py restore storage-key-writer --from release
packet=.research-cache/evidence/pattern-in-scope/storage-key-writer-20261113
python3 -O "$packet/review_saved.py" "$packet"
```

[Public Rust codec runtime](../../../../../benchmarks/results/2026-11-13-surface-storage-keys/README.md)
compares the direct host adapter with stock Rust, Core, std.be and a one-call
scratch-buffer control on resident and growing Vecs.
