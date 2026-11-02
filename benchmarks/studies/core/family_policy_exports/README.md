# Optional HashMap policies and the Core compiler

The client fills a checked map, reserves capacity, removes its keys and returns their digest. Three historical library sources expose the same default operation. The original and separately defined opt-in policy load 88 procedures in five files. Putting the opt-in policy inline loads 105 procedures in the same five files.

```sh
./benchmarks/bench study core-family-policy-export-instructions
./benchmarks/bench study core-family-policy-export-instructions -- --full
./benchmarks/bench study core-family-policy-export-instructions -- --role after --form inline --reference-control --artifacts /tmp/vive-policy
```

The default counts one complete historical `nativeC export` per source form. The full selection runs twice per form with the original, pre-unification and post-unification compilers. A single `--form` selects one compiler process. The optional reference control loads the same source and executes an empty map history returning 7. It lets a reader locate work shared with the reference executor.

Valgrind Callgrind counts guest instructions from process start through exit. Clang 18.1.3 compiles the emitted C at `-O3 -march=x86-64-v3` from standard input, preserving the original ELF translation-unit name. Each artifact directory retains the C unit, object and profile. Use `callgrind_annotate --inclusive=yes --auto=no PROFILE` to inspect the compiler. The original compiler requires Lean 4.19.0 on the first build. Existing products can be supplied with `--original-core`, `--before-core` and `--core`.

The three fresh historical C files and all three objects matched the archived products byte for byte. The Linux measurement includes every raw observation and the source-loading control. [Measured results](../../../results/2026-11-02-history/evidence/research/core-family-policy-exports.md) · [Single-root source admission cost](https://github.com/vive-code-lang/vive/issues/267)
