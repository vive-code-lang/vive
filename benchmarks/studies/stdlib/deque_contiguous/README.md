# Normalize a prepared deque

This receiver counts the conversion of a wrapped deque into one contiguous run. The original Core and Rust programs fill the ring before the first marker, convert it in place, stop the marker, then drain every resident in logical order. The result must match both the archived digest and an independent fold over the inserted sequence. [Original seven-row table](https://github.com/vive-code-lang/vive/blob/783c0d500be2ef0e769f42051193913746fb0e98/core/bench/deque-contiguous/README.md)

```sh
export RUSTC="$(rustup which --toolchain 1.88.0 rustc)"
./benchmarks/bench study stdlib-deque-marked-contiguous
./benchmarks/bench study stdlib-deque-marked-contiguous --shape full-coprime
./benchmarks/bench study stdlib-deque-marked-contiguous --full --output /tmp/vive-deque.json
./benchmarks/bench study stdlib-deque-marked-contiguous --all-sizes --check-only
```

The default uses the original 65,536-slot full ring split in half. `--full` runs all seven published geometries and `--all-sizes` includes the driver's 256- and 4,096-slot backings. Set `VIVE_DEQUE_CONTIGUOUS_CACHE` to reuse products and `--artifacts DIR` to retain raw counters. Preparation uses a Vive clone with the listed Git revisions, Lean 4.19.0, Clang 18, Rust 1.88.0, Valgrind with headers and an AVX2 Linux host.

The prior implementation cycles individual residents through checked slots. The selected implementation moves a run directly when the gap fits and uses checked occupied block rotation on dense rings. Rust calls `VecDeque::make_contiguous`. On the full half-split, the selected path reduced 1,576,286 guest instructions to 60,026, with 45,163 for Rust. On the full coprime split it reduced 1,510,752 to 322,246, with 471,232 for Rust. [Program, issuer and runtime roles](original.json)

The historical machine lost the original prior-arm traces. Its transcribed counts survived, along with the original selected and Rust raw traces from the replacement machine. Both public source builds reproduced all 21 published counts exactly. The selected emitted C also matched its archived unit byte for byte. The initial three-arm input took 0.27 seconds with the programs cached and the full seven-shape table took 1.22 seconds. Cold public source preparation took 74.70 seconds. The smaller shapes have original selected/Rust counters and new prior-arm counts. [Per-input results](qualification.json)
