# AV1 header source forms

This study runs the complete AV1 header operation on 4,381 byte sequences. The tape includes invalid headers and refusals. The seven original programs consist of hand-written Core and six Surface programs crossing ordinary, temporary and lazy local storage with inline and shared calls. Clang++ and Rust implement the same byte-span and output-pointer interface. All nine use the original C timer and the same tape.

```sh
./benchmarks/bench study surface-av1-header-costs
./benchmarks/bench study surface-av1-header-costs -- --profile original --output /tmp/av1.json
./benchmarks/bench study surface-av1-header-costs -- --subject lazy-shared --mode Oz --compiler-rounds 0 --rounds 1 --repetitions 32
```

The quick profile uses 32 complete tape repetitions per timed process, three rotated rounds at O2 and Oz, and one warm build of each historical subject. The full profile restores 1,000 repetitions and nine rounds, yielding 126 original-arm and 36 baseline observations. Its 21 warm compiler measurements follow the original order. On the qualified Xeon these profiles took 1.07 and 11.11 seconds with prepared tools and products.

The first run needs Python, Lean 4.19.0, Clang, Clang++ and Rust. It fetches the two public inputs when necessary, builds the original Core tools, emits all seven programs and grades the three object profiles. `--lake`, `--clang`, `--cxx` and `--rustc` select the tools. Use `--prepare-only` to populate a cache and `--history-only` to grade the retained original observations. `--artifacts DIR` retains individual commands, their output, emitted C and linked objects. `--rss-control` repeats each warm compiler stage under a native launcher and checks its stdout against the timed run before reporting independent peak RSS.

The runtime clock covers calls to the linked operation, with tape verification and process startup outside the clock. For Surface, the warm compiler clock includes provider query, Surface emission, Core admission, C emission, Clang compilation and shared-library linking. Hand Core starts at admission. The report retains each stage’s wall time, child CPU and launcher RSS, along with generated C bytes and the object, shared-library, executable and stripped executable sizes at O0, O2 and Oz. Linux also records ELF text, data and BSS.

On the public-source rebuild, the six Surface forms ran in about 8.74 ns/header at O2 and 12.33 ns/header at Oz. Clang++ took 9.19 and 17.63 ns/header and Rust took 10.22 and 23.43. The six Surface forms produced identical machine code and relocation records at each optimization level. Hand Core had nearly the same runtime. Warm Surface builds took about 131 ms versus 73 ms for hand Core. The provider-query process took about 4.6 ms and the Surface-emission process, including Python startup, took about 53 ms. [Compiler-budget issue](https://github.com/vive-code-lang/vive/issues/77)

The original experiment used the internal byte-view Surface frontend, the Core issuer at `497d8008c` and the source at `d2bd3e599`. Its reference, sanitizer and source-accounting controls live beside its original producer. The shipping before/after compiler comparison is available through the native `surface-av1-header` benchmark. The original observations, fresh two-build qualification and raw samples are linked below.

- [Original experiment](../../../../docs/research/results/borrowed-byte-calls/header-costs.json)
- [Fresh qualification](qualification.json)
- [Fresh runtime, compiler and artifact observations](observations.json.gz)
