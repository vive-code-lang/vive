# Bounds-checked loop specialization

A Vive procedure that transforms two owned buffers often needs to report a short input or destination after it has already written part of the result. The ordinary compiler can test the requested count against both input lengths once. When it fits, the compiler emits a copy of the loop where proved loads and stores need no bounds branches. If it does not fit, the original checked blocks run and preserve the first failure and every preceding write. The source needs no annotations. [Checked transform](transform.vive) · [Compiler selection and proof](../../../Vive/Optimize/LoopVersion.lean)

The compiler considers one specialized body per direct leaf procedure, up to 24 instruction blocks. It looks for an unsigned less-than test inside a backwards control-flow edge and at least two unresolved accesses using its index. The count must be a word at entry, and each of the one or two selected buffers must already be an owner. The solver starts with the extent facts supplied by the entry test and intersects them across incoming edges. Only an access at the same owner and index in the emitted instruction can consume its proof. Changing the count kills its fact. A check on a third index stays where it can still fail, even inside the specialized body. [Bounds solver](../../../Vive/Optimize/Bounds.lean) · [Native renderer](../../../Vive/Native.lean)

For two distinct slots, the successful guard proves both owners are nonempty and their banks differ. The native adapter allocates each nonempty owner separately. On compilers that support it, Vive passes that information to the vectorizer through `__builtin_assume_separate_storage`. Other compilers receive the same two control-flow paths. The proof covers the Core machine and the selected indices. C emission, the allocator and the C compiler remain part of the trusted backend. [Core allocator](../../../runtime/runtime.c) · [Clang builtin semantics](https://clang.llvm.org/docs/LanguageExtensions.html#builtin-assume-separate-storage)

## Workload and reproduction

The procedure reads each source word, multiplies by three, adds seven with unsigned wraparound, then writes it to the destination. It returns the number written, the first failure reason and the last computed word. A short destination can therefore expose a source read past the last completed store. When both buffers run out on the same iteration, the source load fails first. The regression runner compares every output and cell, with guard words around each buffer, on 1,100 combinations of lengths and requests, including `UINT64_MAX`. It also runs a modified loop that really fails inside the specialized body after a write, and one whose entry count is overwritten before use. [Oracle and regression cases](check.py)

The timed boundary takes two independently allocated buffers that already exist. It includes the call, Vive's row setup, the entry guard, the transformation and its three outputs. Every trial warms the same input, then repeatedly invokes the separately compiled function. Allocation, input generation and verification are outside the timer for all implementations. Rust and C++ use a clipped loop over the common prefix and reproduce the first failing operation. Each implementation must pass the same 1,100 cases before timing. [Vive adapter](adapter.c) · [Rust](transform.rs) · [C++](transform.cpp) · [Timing driver](driver.c)

From `core/`, run the following with built compilers and their matching runtime directories.

```sh
python3 bench/optimizer/loop-version/check.py
python3 bench/optimizer/loop-version/run.py \
  --baseline "$BASE/nativeC" --baseline-runtime "$BASE/runtime" --baseline-revision "$BASE_REV" \
  --candidate "$CAND/nativeC" --candidate-runtime "$CAND/runtime" --candidate-revision "$CAND_REV" \
  --cpu "$CPU" --out /tmp/vive-loop --records /tmp/vive-loop/records
python3 bench/optimizer/cursor-bounds/compile.py \
  --compiler "$BASE/nativeC" --compiler "$CAND/nativeC" --source bench/optimizer/loop-version/transform.vive \
  --cpu "$CPU" --out /tmp/vive-loop-compile
```

## Native and compiler measurements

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
