# Prepared string searches and splits

The drivers build the text, pattern and requested ranges before starting Callgrind. The marked work includes finding the result or consuming the iterator. Each executable then checks the result or complete segment witness against the original case. The default compares Vive, Rust and Clang++ on overlapping reverse match indices in 8,192 bytes.

Use Linux x86-64 with AVX2, Lean 4.19, Clang 18, Rust 1.88 and Valgrind with its development headers. Point `--repo` at a Vive clone containing the public historical commits if the suite checkout is shallow.

```sh
export RUSTC="$(rustup which --toolchain 1.88.0 rustc)"
./benchmarks/bench study stdlib-prepared-string-operations
./benchmarks/bench study stdlib-prepared-string-operations -- --family edges --case ends-shifted
./benchmarks/bench study stdlib-prepared-string-operations -- --stage native-shift-group-screen/32 --all --out /tmp/edge-32
./benchmarks/bench study stdlib-prepared-string-operations -- --list
```

`--all` runs 865 observations in 11 representative source treatments. `--all --all-stages` covers all 11,403 original observations. Use `--jobs N` for independent cases and `--build-jobs N` for source builds. `--check-only` exercises the complete output without collecting instructions. With `--out DIR`, each measured call retains its raw profile, stdout, stderr and report entry. The ordinary source build restores its inputs from public Git and the retained Core edit. `--original-programs DIR` runs the original binaries and `--original-traces DIR` reads their stored Callgrind counts.

The five families cover literal find, reverse find, contains, both split-once directions, exhausted forward and reverse match indices, seven split methods with their original limits, and aligned or shifted prefix and suffix comparisons. Rust and Clang++ standard-library calls provide the controls for those operations. The storage programs compare checked UTF-8 construction, conversion back to bytes, truncation, pop and clear against Rust. The raw validator also measures the earlier Vive implementation. Four shifted-word width trials apply the original edits to the emitted worker, alongside the checked source treatments. Conformance tests exercise early iterator drop.

On the original 64 KiB shifted suffix, the first checked comparison took 630,893 guest instructions and the later checked implementation took 15,872. Rust and Clang++ each took 8,763. The study retains both checked operations and the intermediate width experiments so the source of that change can be examined. [Prepared search and delimiter issue](https://github.com/vive-code-lang/vive/issues/135)

The source build reproduced all 55 distinct original executables across 91 stage copies. It preserves the Rust source filename embedded in each driver and the byte length of the directly launched executable name. On the same held C++ executable, 128 launch-name lengths changed a 65,536-byte absent reverse scan from 2,037,763 to 2,424,829 instructions with an identical result. Twelve lengths reproduced the original 2,043,907. At the slow placement the debugger observed the two-byte needle at offset 4,068 in a 4 KiB page, where glibc takes its page-crossing comparison path. The three sampled debugger runs preserved the complete output and the unobserved instruction count. [Qualification](qualification.json)
