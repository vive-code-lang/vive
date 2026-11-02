# Finite grid relations in the historical Rust backend

These three Core revisions lowered `byte_rows_relation` to Rust. The program classifies finite sets of strided byte intervals before a CYUV decoder borrows three planes. The inputs include ordinary 3:1 and 97:1 pitches, a 257:1 period and prefix, sparse and nonintegral pitches, a single row, shifted starts and two extreme extents.

Run one geometry with `./benchmarks/bench study core-rust-stride-geometry --job ratio-257 --target generic`. The first invocation stages each compiler from a public Git base and its retained delta, builds Lean's nativeRust executable and emits the checked relation. Subsequent runs reuse the compiled products. Add `--rounds 17 --seed 78124` to use the original round count and seed. On Linux, `--cpu N` pins the timing process and its children. Use `--prepare-only` to build before reserving a timing core.

Each process calls one shared-library entry with sixteen coordinate tuples that shift both grid starts by the same amount. An independent interval search grades the full classification sum. The two very large inputs use the run-skipping issuer and periodic C++ control, as in the original experiment. Their extents describe coordinates, so measuring them does not require a correspondingly large buffer.

The public four-arm C-emitter cases and the registered five-arm CYUV decoder retain their own inputs and units. [Core C-emitter cases](../README.md) · [Registered CYUV decoder](../../../ffmpeg/reservation_products/images/cyuv-stride/README.md) · [Original per-geometry measurements](original-geometry.json.gz) · [Fresh results](RESULTS.md)
