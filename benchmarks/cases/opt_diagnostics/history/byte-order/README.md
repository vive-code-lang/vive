# Checked lexicographic byte loops

The native compiler recognizes an ordinary forward loop over two read-only byte views. It follows the checked control-flow edges through both length tests, both loads, the unsigned comparisons, the increment and the three return paths. The application chooses the result word for each outcome. The compiler requires private, distinct cursor, length and byte registers. It checks the actual exit for each load and permits aliases between the read-only inputs. A different stride, missing length test or different write retains the original program.

The generated code compares the common prefix, then compares lengths when the prefix is equal. A complete first word can decide the result directly. The runtime reads that word through unaligned-safe copies, converts to big-endian significance on known-endian machines, and uses `memcmp` for a remaining equal prefix. The portable path compares the first byte before calling `memcmp`. An empty common prefix performs no read. The public entry checks the result pointer and both borrowed extents and rejects an output that overlaps an input.

The Lean plan contains the actual two checked reads, their shared index, success edge and refusal destinations. Separate proofs establish scalar equivalence of bounded prefix comparison, guarded byte reads, exact cursor increments, fixed-width big-endian ordering and splitting after a tied prefix. The C ABI, libc and target code are checked by execution. [Recognition and proofs](../../../Vive/Values/ByteOrder.lean) · [C helper](../../../runtime/values.h)

## Native cost

The unchanged input is `ports/defradb/unique_index/compare.vive` at application source `d05223aa7e2d0e6cd42e74ee3c140e64fbbca323`. The scalar compiler is `ac1449dccfc3cd00e546c38cb8deb851365fa99b`. All four arms expose the same checked two-view ABI and encode the three possible results. The Rust control uses safe slice comparison after its FFI checks and handles empty views directly. C++ explicitly handles the first word. C and C++ used `-O3 -march=x86-64-v3`. Rust 1.99.1 used optimization level 3 and the same CPU target.

Each of ten input distributions ran at three matched public entry placements under Clang 18 and GCC 13. Every cell ran all 24 arm orders twice. All 2,880 four-arm groups matched their expected results. We retained 11,520 timed and 240 warm-up processes, each pinned to CPU 94; its sibling was 99.3% idle over this run. Numbers below are median nanoseconds per public call at entry-address residue zero.

| Toolchain | Input | Scalar Vive | Vive | Rust | C++ |
| --- | --- | ---: | ---: | ---: | ---: |
| Clang | Real twin/canary IDs | 6.72 | 4.72 | 6.56 | 5.38 |
| GCC | Real twin/canary IDs | 7.51 | 4.82 | 7.57 | 5.06 |
| Clang | Equal 40-byte IDs | 35.25 | 6.38 | 6.69 | 8.05 |
| GCC | Equal 40-byte IDs | 32.05 | 6.73 | 7.81 | 7.72 |
| Clang | About 4 KiB, last byte differs | 2,798.32 | 79.01 | 80.27 | 78.91 |
| GCC | About 4 KiB, last byte differs | 2,789.09 | 77.87 | 77.55 | 77.89 |
| Clang | About 4 KiB, first byte differs | 3.82 | 4.71 | 6.56 | 5.38 |
| GCC | About 4 KiB, first byte differs | 4.06 | 4.82 | 7.57 | 5.06 |
| Clang | Mixed | 1,234.52 | 37.58 | 38.62 | 37.59 |
| GCC | Mixed | 1,225.99 | 37.84 | 38.46 | 38.04 |

Against scalar, the middle half of paired ratios favored Vive in 25/30 Clang cells and 24/30 GCC cells, and favored scalar in five and four respectively. Against Rust, 15 Clang and 17 GCC cells favored Vive, and three per toolchain favored Rust. Against tuned C++, 15 Clang and 13 GCC cells favored Vive, with the other intervals spanning one. A separately tested byte-first variant made the real conflict keys slower under both compilers. [All medians](native-cells.tsv) · [Paired ratios and quartiles](native-ratios.tsv) · [Inputs](clock.c)

Across eight source cases and 18 counterbalanced pairs per phase, candidate/parent geometric means of paired median wall time were 1.006 for Vive export, 1.010 for downstream Clang and 1.018 for downstream GCC. For this comparator the C compile rose from 36.5 to 38.2 ms with Clang and 32.7 to 37.4 ms with GCC. Object text rose from 192 to 327 bytes and from 220 to 397 bytes respectively. [Compiler-cost cells](compiler-cells.tsv)

## Actual database path

Rust DefraDB revision `76e33a06a85d4e5108a59f2aac92070df70e51de` calls `incoming_precedes_holder` while resolving a live unique-index conflict. The existing binding from `3330324b68d2821b80b885717c957ab23881cb78` borrows the entire UTF-8 IDs and uses the Vive result on success. A native refusal takes the existing Rust comparison. The Rust source, binding and other native archives were held fixed while replacing the generated comparator. The CLI used the original offline, locked `super-dev` profile and Rust 1.99.1.

A public replay started two real peers with separate stores. Each created a different document with the same unique handle before connecting, exchanged both documents and two distinct canaries, then reopened both stores independently with P2P disabled. Stock Rust paired with the scalar, plain-`memcmp` and selected Vive CLIs returned the same four rows and the smaller twin as index owner in all four live/reopened observations. Each run made 50 HTTP requests. Reversing just the success codes in the Vive source made both nodes and both reopened stores return the larger twin. The unchanged stock oracle rejected that build at its index-owner check. This establishes that the database decision uses the generated code. Database throughput was not timed. [Port and binding](../../../../ports/defradb/unique_index) · [Observed decisions](db-replay.json)

## Qualification

The integration parent `4756f796abbe321450298ee69317993814044aa2` contains a separate same-view move optimization. The composed compiler built 370 targets and audited 5,860 public theorem declarations with `propext`, `Quot.sound` and `Classical.choice`. Among 1,655 frozen export requests, 1,129 refusals retained their diagnostics and 526 succeeded. Only the actual DefraDB comparator changed. The integrated tools reproduced all 44 measured C files, objects, placement scripts and linked kernel executables (425,562 bytes).

The checked machine passed 4,480 complete frames and selected only the eligible source variants. GCC and Clang each passed 13,440 full native frames, including changed tags, a stride-two loop and a missing view check with a real refusal. Against a separate Rust byte-key fixture, each toolchain matched 74,244 direct pairs and 896 prefix scans over 270 map entries. All four benchmark arms passed the public boundary/alias checks under their respective compilers. Native generic and v3 x86, the portable byte path, ASan/UBSan and emulated AArch64 and big-endian s390x each passed 2,688 protected-page cases, 432 shared-view calls, 46 refusals and three null-empty calls.

## Reproduce

Build the parent and selected Core trees with `lake build`. Use an empty output directory per compiler or check. From the selected Core directory, with the variables below pointing to those trees and the unchanged comparator source:

```sh
bench=bench/optimizer/byte-order
python3 "$bench/check.py" --source "$SOURCE" --work "$OUT/reference"
for cc in clang-18 gcc-13; do
    python3 "$bench/check.py" --source "$SOURCE" --cc "$cc" --work "$OUT/$cc"
done
.lake/build/bin/nativeC export "$SOURCE" byte_compare vive_entry > "$OUT/compare.c"
clang-18 -std=c11 -O3 -I runtime "$bench/edges.c" "$OUT/compare.c" -o "$OUT/edges"
"$OUT/edges"
```

For the timed kernel use the same 1.99.1 Rust compiler and supply a free core and a new output directory. Repeat with `gcc-13` and `g++-13` for the other C toolchain.

```sh
python3 "$bench/measure.py" --parent-core "$PARENT_CORE" --candidate-core "$PWD" \
    --ports "$(dirname "$SOURCE")" --out "$OUT/timing-clang" \
    --parent-revision "$PARENT_REV" --candidate-revision "$CANDIDATE_REV" \
    --port-revision d05223aa7e2d0e6cd42e74ee3c140e64fbbca323 \
    --cc clang-18 --cxx clang++-18 --rustc "$RUSTC" --cpu "$CPU" --calls 8192 --cycles 2
```
