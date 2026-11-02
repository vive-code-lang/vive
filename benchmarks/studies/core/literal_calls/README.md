# Small literal loop calls in N64 ADPCM

The original N64 program calls one checked worker eight times, once for each predictor lane. Core `f744557e` marks lanes four through seven for Clang to inline at `-O2`. Its parent is `1ff4112a`. The candidate preserves the original loop, partial writes and refusal behavior. A separately factored N64 program exercises the same decoder with a different call structure.

```sh
./benchmarks/bench study core-literal-loop-call-exports -- --cache /tmp/vive-early-n64
./benchmarks/bench study core-literal-loop-call-exports -- --cache /tmp/vive-early-n64 --full --unification --registry all --report /tmp/n64-compiler.json
python3 -I benchmarks/studies/ffmpeg/reservation_products/prepare.py build n64-vadpcm --cache /tmp/vive-ffmpeg --repo .
./benchmarks/bench study ffmpeg-n64-literal-calls -- --cache /tmp/vive-early-n64 --sdk-cache /tmp/vive-ffmpeg
./benchmarks/bench study ffmpeg-n64-literal-calls -- --cache /tmp/vive-early-n64 --sdk-cache /tmp/vive-ffmpeg --full --unification --artifacts /tmp/n64-lanes --report /tmp/n64-lanes.json
```

The first compiler run restores public sources and builds the two historical issuers with Lean 4.19.0. `--parent-core`, `--candidate-core`, `--before-core` and `--core` reuse existing compiler checkouts. `--check-only` runs the checked source and output comparisons without Callgrind. The two small source patches recover the actual unrolled and factored `n64.vive` files against the shared `1c074d64` port snapshot. The other 109 Vive inputs match that snapshot. The post-unification source removes the retired `import storage` spelling when using the unified standard library.

The compiler study selects one unrolled export by default. `--case` selects a single input. `--full` measures the original five whole `nativeC export` processes in parent/candidate/candidate/parent order and builds the independent Clang speed, Clang size and GCC speed objects. The HTTP response and its header add the original selection controls. `--registry changed` reissues the 25 affected public roots. `--registry all` also rechecks every original admission and refusal. An aggregate of these independently compiled objects measures that export inventory.

The registered study replaces one object in the seven-member ADPCM provider archive and relinks the actual `AVCodec` client. Its counter uses `--toggle-collect=vive_adpcm_decode_frame`, the original callback boundary. The default runs seven packet/fault histories and one marked 9-byte block. `--shape whole` selects all 803 blocks in two packets. `--full` checks the original 49 histories and independently selects lanes zero through three, four through seven, or all eight. The 25,696 publisher PCM bytes, first retained frame, refusal results and allocator/finalizer events are checked outside the measurement. The FFmpeg SDK setup and source licensing are documented with the [registered N64 product](../../ffmpeg/reservation_products/audio_codecs/n64-vadpcm/README.md).

`--case http-header --broad-http` compares the accepted four-through-eight heuristic with the earlier 32-bound trial. It applies the retained call-site delta to the original public issuer’s generated C, then verifies every destination byte and counts the exported worker itself. `--full` selects all seven successful and refused HTTP histories.

The prepared default took 5.75 seconds for the compiler and 4.80 seconds for the registered decoder on a Xeon 8573C. Check-only took 0.36 and 3.95 seconds. The corrected FFmpeg C control uses its original registered callback and checks the same 32-byte and 25,696-byte PCM outputs.

`--copy-controls` restores one disjoint-copy branch in the emitted CBOR and HTTP response units. It compares complete native text, seven original CBOR histories and 140 HTTP output/refusal calls. The [compiler comparison](../../../results/2026-11-02-history/evidence/research/core-literal-loop-call-exports.md) and [registered decoder comparison](../../../results/2026-11-02-history/evidence/research/ffmpeg-n64-literal-calls.md) include both selected issuers and the original controls.
