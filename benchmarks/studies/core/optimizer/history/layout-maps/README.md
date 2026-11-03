# Equal-width field maps

The ordinary WAVE source declares `private map wav_swap24 u24be u24le word_identity`. The native backend recognizes the checked forward map and emits a byte permutation. The same optimization applies to every equal-width pair of the nine byte layouts, including native word-sized fields and packed 24-bit samples. The WAVE source was unchanged throughout this experiment.

## Lowering and its limits

The matcher checks the instructions and successors for entry, output capacity, cursor initialization, input loads, the resolved mapper, output stores and return. The mapper must return success immediately. The whole-procedure lowering applies to widths greater than one. A disjoint identity map becomes a copy. An in-place identity map returns its checked length. Endian conversions use unaligned word copies and byte swaps for 16-, 32- and 64-bit fields. Packed 24-bit fields use three 16-byte shuffles per complete 48-byte group on supported targets. Other targets and the tail use scalar byte permutations.

An overlapping internal call reads a whole field before writing its lanes and reads the next field from the newly updated memory. Public host calls still refuse overlapping mutable and input views. An undersized output or partial input field refuses before the first write. We retained the previous one-byte lowering after a whole-procedure prototype slowed small real FIFO exchanges by 4–6%.

Lean proves the capacity preflight, exact cursor advance, lane decoding, ordered writes on shared memory and bounds of every shuffle load and mask. The selector records the checked instructions it matched. The proof covers these operations and permutations; native ABI behavior and C translation are exercised separately. [Checked map and proofs](https://github.com/vive-code-lang/vive/blob/ac1449dccfc3cd00e546c38cb8deb851365fa99b/core/Vive/Values/IdentityMap.lean) · [Backend](https://github.com/vive-code-lang/vive/blob/ac1449dccfc3cd00e546c38cb8deb851365fa99b/core/Vive/Values/Native.lean)

## Public WAVE kernel

We ran the unmodified `wav_swap_pcm` from application revision `d05223aa7e2d0e6cd42e74ee3c140e64fbbca323` against compiler parent `230051d1a050fc3a38c9894678fba18d89067366`, this compiler, safe Rust 1.95 fixed-size chunks and C++ with hand-written SSSE3 for packed 24-bit. C/C++ used `-O3 -march=x86-64-v3`, and Rust used the same CPU target at optimization level 3. Each measured shape at each of three function placements ran in all 24 arm orders twice. Across the two C toolchains this gives 2,880 matched groups, 11,520 timed children and 240 warm-up children. All were pinned to CPU 54. SMT sibling 55 was 99.2% idle during the combined native and compiler-cost runs.

Median nanoseconds per checked ABI call at entry address residue zero follow. Short inputs use 1–16 samples. Wide inputs use 1,024–1,039. The mixed loop alternates these lengths across the four bit depths.

| C compiler | Input | Parent | Vive | Rust | C++ |
| --- | --- | ---: | ---: | ---: | ---: |
| Clang 18 | Mixed | 522.04 | 32.67 | 35.09 | 32.17 |
| GCC 13 | Mixed | 670.54 | 37.46 | 38.77 | 36.67 |
| Clang 18 | Wide 24-bit | 1,942.22 | 91.72 | 113.83 | 93.77 |
| GCC 13 | Wide 24-bit | 1,769.69 | 100.01 | 121.05 | 100.35 |
| Clang 18 | Wide 32-bit | 1,681.13 | 75.32 | 73.14 | 72.94 |
| GCC 13 | Wide 32-bit | 2,459.39 | 91.11 | 87.00 | 90.36 |

Of the 30 cells under each compiler, 22 had the entire middle half of paired Vive/parent ratios below one. One GCC refusal cell regressed by 1.3% at the median. Against Rust the middle half favored Vive in 12 Clang and 20 GCC cells, and favored Rust in six and three respectively. Against hand-vectorized C++, eight Clang and 11 GCC cells favored Vive, while ten Clang and one GCC cell favored C++. Placements and short cases matter. These are public kernel timings. [Every cell](native-cells.tsv) · [Paired ratios and quartiles](native-ratios.tsv) · [Native controls](https://github.com/vive-code-lang/vive/blob/ac1449dccfc3cd00e546c38cb8deb851365fa99b/core/bench/optimizer/layout-maps/controls.cpp)

Compiler-cost measurements use 18 matched pairs for each of eight unchanged source cases in each phase. The geometric mean of paired median candidate/parent wall times was 1.000 for Vive emission, 1.041 for downstream Clang compilation and 1.075 for downstream GCC. WAVE C compilation rose from 62.4 to 80.5 ms with Clang and from 72.2 to 133.8 ms with GCC. Emitted WAVE C shrank from 9,595 to 6,107 bytes, but total object text grew from 1,041 to 2,350 bytes with Clang and from 1,318 to 6,105 with GCC. [All compiler-cost cells](compiler-cells.tsv)

## Correctness and application checks

The checked machine matched an independent byte oracle on 3,378 frames across 26 procedures. Clang and GCC each ran the same frames at three placements for both generic x86-64 and x86-64-v3. Each of those four builds also checked 1,664 calls at protected page boundaries and 2,016 public/internal alias cases. Changing any of three checked preflight edges or initializations kept the scalar path. Each of the eight actual benchmark objects matched its complete input, output, result word and refusal oracle on 4,137 frames. The AArch64 vector path and the s390x big-endian scalar path each matched 29,784 native calls under QEMU. The selected core built 364 targets. Its audit checked 5,777 theorem declarations using `propext`, `Quot.sound` and `Classical.choice`.

Across 1,655 attempted exports, all 1,129 refusals retained their diagnostics and all 526 successful exports still compiled. Eight generated C files changed. These were WAVE sample conversion, image scaling and six MP3 procedures.

- WAVE matched 96 RF64/auto outputs, 24 stock/strict RF64 cases and 12 RIFX cases, including refused writes, live pipes and two sparse tables exceeding 4 GiB. The large registered stock mux also matched 15 size/mode cases.
- The instrumented MP3 requantizer matched all 147,456 spectral words over 256 granules and eight refusals. The fixed decoder matched stock over file and pipe for 18 real inputs and three authored fixtures.
- Parent and selected image scalers matched each other on all 7,700,748 output bytes across 510 tight/padded cases and each passed 11 refusals. All active pixels matched stock. In 36 monochrome cases, 108 output bytes differed from stock only in unused end-of-row bits. The parent had the same differences.
- On FIFO application revision `717c911b1f315639604e2b26d699ca1ba67f8622`, nine generated translation units, their objects, the checked archive and the relinked resident benchmark were byte-identical to the parent. Normal and sanitized public checks each passed 29,400 operations, 10,219 callbacks and three real media cases, including a source mutant detected by the media checks. The FFmpeg adapter binaries contain build-path strings and differ across build directories.

## Reproduce

Build the two Core trees with `lake build`. From the selected Core directory run the commands below with fresh output directories. The WAVE file is under `ports/ffmpeg/wav_container.vive` at the application revision above. Run the native measurement block once with `CC=clang-18` and once with `CC=gcc-13`, using the same output directory. Its per-phase child files use exclusive creation.

```sh
bench=bench/optimizer/layout-maps
python3 "$bench/maps_check.py" --work "$OUT/reference"
lake env lean --run "$bench/Prefix.lean" "$OUT/reference/maps.vive"
for arch in x86-64 x86-64-v3; do
  for cc in clang-18 gcc-13; do
    python3 "$bench/maps_check.py" --cc "$cc" --arch "$arch" --work "$OUT/maps-$cc-$arch"
    python3 "$bench/edges.py" --cc "$cc" --arch "$arch" --work "$OUT/edges-$cc-$arch"
  done
done
for phase in build qualify time; do
  python3 "$bench/measure.py" "$phase" "$CC" --parent-core "$PARENT_CORE" \
    --candidate-core "$PWD" --wave "$WAVE" --out "$OUT/native" --cpu "$CPU"
done
python3 "$bench/qualify.py" --out "$OUT/native"
```
