# Bounds-checked loop specialization

A Vive loop over two owners may have to report a short buffer after writing part of the result. The ordinary compiler emits a specialized copy of a short loop body. At the header it tests whether the unsigned index is strictly below the stop and fits the selected owners. In that interval the compiler knows which arm the source comparison takes for equality, less-than or less-than-or-equal, with the index on either side. While all tests hold, the body can run without separate branches at each proved load or store. On the first uncovered iteration, control returns to the original header with the current index, words and owners. The source needs no annotations. [Checked transform](transform.vive) · [Compiler selection and proof](../../../Vive/Optimize/LoopVersion.lean)

The compiler considers one body of at most 16 blocks in a procedure of at most 96 blocks. It requires a backedge to the header and at least two unresolved indexed accesses that the specialized body can prove. Only direct scalar, test and memory operations qualify inside the body. A prefix can calculate the count, allocate the owners or join forked children. At the taken successor, the bounds solver starts with the successful header checks. It intersects facts across *every* interior edge, including one that revisits the body without going through the header. Normal code entering the middle of the original body keeps the original checks. At the endpoint, the original test decides whether an inclusive loop performs its final store. If an equality loop starts beyond its stop, the original body can still make partial writes and fail at a later read. [Region projection](../../../Vive/Optimize/LoopRegion.lean) · [Bounds solver](../../../Vive/Optimize/Bounds.lean)

When the procedure has already cached an owner, the new body reuses its pointer and length. An owner acquired later can be captured when control enters the loop. The compiler checks that each instruction inside the body preserves that descriptor. Fast backedges reuse it. An external jump back to the header captures the current allocation again. For different live slots, the positive header test proves both allocations are nonempty and their banks differ. Clang can use that fact to vectorize without testing pointer distance. The proof covers the Core machine. C emission, allocation and the C compiler remain part of the trusted backend. [Descriptor proof](../../../Vive/Optimize/Descriptors.lean) · [Native renderer](../../../Vive/Native.lean) · [Clang builtin semantics](https://clang.llvm.org/docs/LanguageExtensions.html#builtin-assume-separate-storage)

## Workload and reproduction

The procedure reads each source word, multiplies by three, adds seven with unsigned wraparound, then writes it to the destination. It returns the number written, the first failure reason and the last computed word. A short destination can therefore expose a source read past the last completed store. When both buffers run out on the same iteration, the source load fails first. The regression runner compares every output and cell, with guard words around each buffer, on 1,100 combinations of lengths and requests, including `UINT64_MAX`. It also runs a modified loop that really fails inside the specialized body after a write, an overwritten count, an entry that bypasses the header, and an interior backedge that invalidates the original index. [Oracle and regression cases](check.py)

The timed boundary takes two independently allocated buffers that already exist. It includes the call, Vive's row setup, the entry guard, the transformation and its three outputs. Every trial warms the same input, then repeatedly invokes the separately compiled function. Allocation, input generation and verification are outside the timer for all implementations. Rust and C++ use a clipped loop over the common prefix and reproduce the first failing operation. Each implementation must pass the same 1,100 cases before timing. [Vive adapter](adapter.c) · [Rust](transform.rs) · [C++](transform.cpp) · [Timing driver](driver.c)

The second workload exports a copied word buffer. Its count and two scratch owners are established after procedure entry. It returns a digest over the first error, the last computed word and every completed store. The same word-buffer checks run on each compiler or control, including allocation refusal for each of the three owned buffers. Adversarial Vive variants replace a buffer, swap two equally sized buffers before reentering the header, or join a fork that modifies both the payload and request. The raw machine supplies an independent reference for these paths. [Post-allocation workload](owned-prefix.vive) · [Full export driver](frame-driver.c)

The full export timer includes the input allocation and copy, both scratch allocations, payload copy, transform, final digest and release. The Rust and C++ controls run their existing transform behind a shared C adapter that uses the same allocation, copy and digest operations. Pass `--comparison eq` to either timed run to use the source spelling `eq index stop -> done body`. For these loops the cursor starts at zero, so the same Rust and C++ controls reproduce the first failure and all outputs. Inclusive spellings have separate native and raw-machine correctness cases. Their numbers compare the complete call with common outer machinery. [Control adapter](frame-control.c)

From `core/`, run the following with built compilers and their matching runtime directories.

```sh
python3 bench/optimizer/loop-version/check.py
python3 bench/optimizer/loop-version/run.py \
  --baseline "$BASE/nativeC" --baseline-runtime "$BASE/runtime" --baseline-revision "$BASE_REV" \
  --candidate "$CAND/nativeC" --candidate-runtime "$CAND/runtime" --candidate-revision "$CAND_REV" \
  --cpu "$CPU" --out /tmp/vive-loop --records /tmp/vive-loop/records
python3 bench/optimizer/loop-version/run.py --workload frame \
  --baseline "$BASE/nativeC" --baseline-runtime "$BASE/runtime" --baseline-revision "$BASE_REV" \
  --candidate "$CAND/nativeC" --candidate-runtime "$CAND/runtime" --candidate-revision "$CAND_REV" \
  --cpu "$CPU" --out /tmp/vive-frame --records /tmp/vive-frame/records
python3 bench/optimizer/cursor-bounds/compile.py \
  --compiler "$BASE/nativeC" --compiler "$CAND/nativeC" --source bench/optimizer/loop-version/transform.vive \
  --export bench/optimizer/loop-version/owned-prefix.vive transform_frame --cpu "$CPU" --out /tmp/vive-loop-compile
```

## Equality and inclusive loop comparisons

Compiler `8cd1bcc` and parent `0bef5ed` built the same two workloads with the equality spelling. Both timed procedures start at index zero. The borrowed call reports the first failing operation and all preceding writes. The copied export includes its three allocations, copies, transform, digest and release. Rust and C++ use the shared outer adapter for the copied export. The table reports median time ratios from 24 paired trials per input on CPU 68. [960 borrowed timings](results/comparisons/transform-eq-linux.tsv) · [960 copied timings](results/comparisons/frame-eq-linux.tsv)

| Input | Borrowed / parent | Borrowed / Rust | Borrowed / C++ | Copied / parent | Copied / Rust | Copied / C++ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Zero words | 1.000 | 1.016 | 1.173 | 1.003 | 0.950 | 0.942 |
| 15 words | 0.714 | 1.871 | 1.445 | 1.011 | 1.007 | 1.017 |
| 32 words | 0.415 | 1.009 | 1.107 | 0.863 | 1.108 | 1.111 |
| 4,096 words | 1.000 | 0.998 | 1.002 | 0.820 | 1.004 | 1.002 |
| 131,072 words | 0.990 | 0.991 | 0.989 | 0.937 | 0.997 | 0.998 |
| Both short, 4,095 words written | 1.000 | 1.003 | 1.004 | 0.805 | 1.001 | 1.003 |
| `UINT64_MAX` requested, 16 words written | 0.270 | 0.980 | 0.960 | 0.928 | 1.045 | 1.039 |

For already-owned buffers the 15-word, 32-word and max-request cases improved in all 24 pairs. The 32-word call fell from 14.52 to 6.03 ns and the max request fell from 15.36 to 4.17 ns. Rust still took 5.35 ns on 15 words versus Vive's 10.02 ns. At 4,096 words the complete copied call fell from 10.64 to 8.71 µs, faster in 22 of 24 pairs. Its new/parent interquartile range was 0.805–0.839. Against Rust and C++ the ranges were 1.000–1.029 and 0.997–1.016. The copied 32-word case was slower than Rust in all 24 pairs. The borrowed entry grew from 623 to 646 bytes and the copied entry grew from 628 to 786 bytes. [Borrowed distributions and sizes](results/comparisons/transform-eq-linux.json) · [Copied distributions and sizes](results/comparisons/frame-eq-linux.json)

The release audit checked 4,197 public theorem declarations. All 371 existing compile/export requests on 115 files kept their output, diagnostics and exit status. The DefraDB limit and backward cursor adapters emitted identical C and passed with both builds. All six unsigned comparison spellings were exercised under GCC, GCC with ASan/UBSan, and Clang LTO. The endpoint cases cover an equality loop starting beyond its stop, an inclusive final write, a short owner and high-bit cursors. In 16 paired compiler trials on CPU 88 the borrowed equality transform's wall time ratio was 0.986 (interquartile range 0.978–1.005). The copied equality export's ratio was 0.994 (0.978–1.009). [544 compiler samples](results/comparisons/compile.tsv) · [Endpoint and raw-machine runner](check.py)

## Loop-header and post-allocation results

Compiler `2e65e2b` and its parent `ec55d36` were built from clean Git archives. Clang 18.1.3 and Rust 1.95.0 targeted x86-64-v3 on a Xeon Platinum 8573C. Each cell below gives median elapsed time relative to the named control across 24 paired trials on CPU 68. Each method appeared six times in each running position. Ratios below one favor Vive. [Borrowed-buffer measurements](results/header/transform-linux.tsv) · [Copied-export measurements](results/header/frame-linux.tsv)

| Input | Borrowed / parent | Borrowed / Rust | Borrowed / C++ | Copied / parent | Copied / Rust | Copied / C++ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Zero words | 1.115 | 1.143 | 1.330 | 1.009 | 0.959 | 0.934 |
| 15 words | 0.741 | 1.932 | 1.463 | 1.009 | 1.012 | 1.008 |
| 32 words | 0.980 | 0.976 | 1.070 | 0.905 | 1.126 | 1.132 |
| 4,096 words | 0.988 | 0.999 | 1.001 | 0.819 | 1.003 | 1.003 |
| 131,072 words | 0.996 | 0.979 | 0.990 | 0.924 | 0.985 | 0.984 |
| Short source, 4,095 words written | 0.997 | 1.004 | 1.001 | 0.802 | 0.993 | 0.997 |
| Short destination, 4,095 words written | 0.997 | 1.004 | 1.002 | 0.817 | 1.008 | 1.009 |
| Both short, 4,095 words written | 0.996 | 1.002 | 1.004 | 0.793 | 0.990 | 1.006 |
| `UINT64_MAX` requested, 16 words written | 0.311 | 0.977 | 0.882 | 0.951 | 1.090 | 1.080 |

For 4,096 words, the complete copied call took 8.30 µs versus 10.21 µs with the parent. All 24 pairs favored the new compiler, with an interquartile range of 0.808–0.836. Against Rust and C++ with the common adapter, the interquartile ranges were 0.978–1.029 and 0.976–1.017. At 131,072 words, the complete call took 895 µs versus 997 µs, with 23 of 24 paired trials faster. Clang vectorized the post-allocation transform four words at a time with four-way interleaving. The complete Vive entry grew from 538 to 787 bytes. The controls each have a 621-byte outer entry plus their separately compiled transform. [Copied-export quartiles, symbol sizes and toolchains](results/header/frame-linux.json)

For already-owned buffers, the 15-word call fell from 13.47 to 9.78 ns. Rust took 5.26 ns. The max request with a short buffer fell from 12.97 to 4.03 ns, with all 24 trials faster. The zero-word call took 2.54 ns versus 2.25 ns for the parent. The compiled entry shrank from 610 to 411 bytes. [Borrowed-buffer quartiles, symbol sizes and toolchains](results/header/transform-linux.json)

Across the 354 existing example and benchmark compile/export requests, only the standalone transform changed. The other 135 successful compilations and 218 refusals retained identical outputs and diagnostics. The published DefraDB limit and backward cursor adapters passed their native tests with both compilers and emitted identical C. In 16 paired compiler trials per program on CPU 88, the median new/parent wall-time ratios were 0.980 for the borrowed transform, 1.003 for the copied export, and 1.013 for the 1,024-arm scatter stress case. Their interquartile ranges were 0.955–1.003, 0.991–1.020 and 0.996–1.043. [480 compiler samples](results/header/compile.tsv)

## Initial whole-procedure comparison

Clean Git archives of parent `990f82e` and compiler `1da5a37` built the same source with Clang 18.1.3 on a Xeon Platinum 8573C. A valid 4,096-word call took 0.92 µs with the new compiler and a valid 131,072-word call took 46.21 µs. At the larger size, Vive, Rust and C++ had paired ratios near one. On 15 words, Vive took 12.26 ns, more than twice the Rust control. [Toolchains, flags and quartiles](results/transform-linux.json) · [960 native timings](results/transform-linux.tsv)

| Input | Vive ns | Vive / parent | Vive / Rust | Vive / C++ |
| --- | ---: | ---: | ---: | ---: |
| Zero words | 2.01 | 1.313 | 0.988 | 1.183 |
| One word | 2.34 | 1.105 | 0.700 | 1.167 |
| 15 words | 12.26 | 1.131 | 2.440 | 1.918 |
| 32 words | 5.98 | 0.256 | 1.000 | 1.099 |
| 4,096 words | 918.87 | 0.324 | 1.006 | 1.010 |
| 131,072 words | 46,214.53 | 0.527 | 0.997 | 0.999 |
| Short source, 4,095 words written | 925.06 | 0.326 | 1.012 | 1.013 |
| Short destination, 4,095 words written | 856.73 | 0.301 | 1.005 | 1.003 |
| Both short, 4,095 words written | 858.38 | 0.302 | 1.010 | 1.009 |
| `UINT64_MAX` requested, 16 words written | 12.53 | 1.074 | 3.075 | 2.913 |

Each ratio is the median of 24 paired full-call trials on CPU 68. Lower values favor Vive. For 4,096 and 131,072 valid words the new/parent interquartile ranges were 0.322–0.334 and 0.503–0.539. The 15-word range was wider at 0.842–1.206. Against Rust and C++ on the large valid case, the interquartile ranges were 0.984–1.028 and 0.985–1.029. The compiled entry grew from 198 to 610 bytes. Disassembly showed packed 64-bit arithmetic in the new entry, including in the short-buffer path selected by the C compiler. Rust used 654 entry bytes and C++ used 287.

The same two Vive compilers compiled 14 programs in 16 paired trials each on CPU 88. The transform's separate wall-time medians were 4.530 and 4.542 ms. The median of paired new/parent time ratios was 1.008, with an interquartile range of 0.982–1.029. The 13 other timing programs emitted identical C. Across the 106 preexisting example and benchmark sources, all 342 default and named-export requests retained identical output, diagnostics and exit status (132 successes and 210 refusals). [448 compiler timings](results/compile.tsv)
