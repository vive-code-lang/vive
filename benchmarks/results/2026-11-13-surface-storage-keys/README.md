# Ascending storage keys through the Rust caller

The [Surface codec](../../../surface/tests/algorithms/storage-uvarint/writer/README.md)
encodes a four-byte payload in 5.99 ns through the pinned DefraDB Rust caller,
versus 4.28 ns for the original Rust implementation. The [std.be client](../../../surface/tests/stdlib/be/README.md)
took 7.93 ns. Encoding includes the public Vec append. The differences shrink
when the Vec needs an allocation. Decoding measures the public reader, including
the borrowed suffix returned to the Rust caller.

## Fixed-width inputs

Medians in ns per completed operation on an Apple M5 Max. Each group cycles
64 distinct integers. Encoding starts with a resident Vec containing a three-byte
prefix and enough spare capacity. Every decode consumes the value and the first
byte of its continuing suffix.

| Operation | Payload group | Stock Rust | Core | Surface | Surface using std.be |
|---|---|---:|---:|---:|---:|
| Encode | Single | 3.51 | 3.81 | 3.71 | 3.71 |
| Encode | Compact | 3.71 | 4.04 | 5.21 | 5.35 |
| Encode | Four bytes | 4.28 | 4.91 | 5.99 | 7.93 |
| Encode | Eight bytes | 5.76 | 5.00 | 5.93 | 7.17 |
| Decode | Single | 1.72 | 2.49 | 2.44 | 2.46 |
| Decode | Compact | 1.76 | 2.51 | 2.46 | 2.48 |
| Decode | Four bytes | 2.16 | 3.10 | 2.88 | 2.80 |
| Decode | Eight bytes | 2.39 | 3.22 | 3.07 | 3.04 |
| Round trip | Four bytes | 5.64 | 7.14 | 8.32 | 8.42 |
| Round trip | Eight bytes | 7.60 | 7.06 | 8.35 | 9.48 |

## Does one writer call help?

The normal checked adapters get the encoding width, resize the Vec and lend its
initialized suffix to the writer. A diagnostic adapter called the same writer
once into a nine-byte initialized array, then appended the used prefix. This
changes both the call count and the destination. In the fixed-width trial the
single-call standalone adapter wrote four-byte payloads in 4.83 ns and eight-
byte payloads in 4.41 ns. The mixed-width trial below uses twelve different
values including zero, marker boundaries, redundant-payload candidates and
the largest word. The growing case constructs a fresh three-byte Vec each
iteration. It includes destruction, allocation and append growth.

| Mixed workload | Stock | Core | Surface direct | Surface scratch | std.be direct | std.be scratch |
|---|---:|---:|---:|---:|---:|---:|
| Resident encode | 4.10 | 4.97 | 6.01 | 5.02 | 6.65 | 8.18 |
| Growing encode | 35.09 | 35.48 | 34.00 | 32.77 | 35.16 | 33.74 |
| Resident round trip | 4.99 | 7.02 | 8.04 | 7.38 | 8.78 | 9.78 |
| Growing round trip | 36.33 | 38.41 | 36.51 | 35.60 | 37.09 | 34.84 |

The paired scratch/direct resident-encode ratio was 0.808 for standalone
Surface and 1.165 for std.be. On growing Vecs it was 0.984 and 0.943.
Neither production adapter changed. Reusing a derived width across the host
and checked writer is a separate experiment; these measurements do not isolate
how much time the width calculation itself costs.

## Conditions and replay

All arms built the actual `storage` crate from
`sourcenetwork/defradb.rs@76e33a06a85d4e5108a59f2aac92070df70e51de`.
The release builds used Rust 1.99.1 and Apple Clang 21, with LTO disabled
consistently. The runs used twelve counterordered blocks per shape, 720 samples
of 131,072 operations for the fixed groups and 288 samples of 98,304 operations
for the mixed groups. Each sample matched an independently computed checksum.
Compilation occurred outside the timers. Cargo build logs include different
cache states and supply no comparative compile-time result.

The [97-file packet](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/surface-key-host-runtime-20261113.tar.gz)
contains both Rust clocks, materialization scripts, generated bindings, source
snapshots, build commands and raw samples. The saved reader rechecks every
checksum and all block/arm counts.

```sh
python3 scripts/artifacts.py restore surface-key-host-runtime --from release
packet=.research-cache/evidence/pattern-in-scope/surface-key-host-runtime-20261113
python3 -O "$packet/saved.py" "$packet"
```

[Fixed-width field lowering](FIXED-FIELDS.md) isolates the public checked field
call and compares its emitted instructions with portable and tuned C.
