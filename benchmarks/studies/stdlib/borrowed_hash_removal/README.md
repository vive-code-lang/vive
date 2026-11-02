# Borrowed removal from populated hash collections

The driver creates an owning map or set, then marks the batch that looks up each caller-supplied key, removes any resident, reads the returned owner and releases it. Preparing packed input, inserting the residents and dropping the survivors happen outside the marks. Every process checks its complete return digest against an independent calculation.

    ./benchmarks/bench study stdlib-hash-map-borrowed-removal-instructions
    ./benchmarks/bench study stdlib-hash-set-borrowed-removal-instructions --all --expect-original
    ./benchmarks/bench study stdlib-hash-map-borrowed-removal-instructions --edition frozen --all

The default runs three implementations on 16 resident short keys with one miss in four. The complete grid also covers empty, singleton, 128 and 1,024 resident inputs, including longer keys. Each count covers two independently populated batches and the report gives instructions per batch. The historical controls construct a temporary owning key in Vive, use a borrowed byte window in Vive, or use transparent C++20 lookup. Rust joins the two frozen compilers and Clang++ in the separate four-arm replay.

The original compiler is `224169b90`. The map study used source `49a6fc255` with its then-uncommitted marked client. The release `00dd8566f` carries that client and reproduced the original C, object and linked programs. The set client comes from `28f671d59`. The source capsule stores their imported Git blobs. The frozen runs reissue these same workloads with `b5df8260c` and `c6014b6e7`. Linux needs Clang/Clang++ 18, Valgrind and Lean 4.19 for uncached issuer builds. Use `--issuer-root DIR` for prebuilt issuers in `DIR/<revision>/core`, and `--traces DIR` to keep Callgrind profiles for annotation.

## Xeon qualification

The original and source-built programs matched all 72 retained instruction counts. At 128 short resident keys, the borrowed map lookup took 54,743 instructions per batch, versus 86,809.5 with a temporary owning key. The borrowed set took 39,667 versus 74,533. Each reported half-instruction represents an average over two complete batches.

On the same historical libraries, the pre- and post-unification compilers produced byte-identical provider objects and clock executables. Their 24 marked inputs had identical guest counts. Two independent 16-block seeds admitted 768 four-arm comparisons on Xeon. Across those inputs, no post/pre, post/Clang++ or post/Rust elapsed ratio exceeded 1.05 in both seeds. The ordinary marked entries took 0.71–0.73 seconds with prepared products, and the four-arm clock defaults took about 0.20 seconds. Raw native times, guest counts, admission, original/fresh object extents and complete output checks are retained separately. [Qualification](qualification-linux.json)

    ./benchmarks/bench study stdlib-hash-map-borrowed-removal-clock
    ./benchmarks/bench study stdlib-hash-set-borrowed-removal-clock --all --blocks 16 --cpu 28 --sibling 29
