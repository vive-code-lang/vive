# Byte-view proof cost in the compiler

This study counts one complete `nativeC export` process. The original inputs are `byte_trim_end`, `byte_find`, the FFmpeg chomp packet procedure, DefraDB UTF-8 validation, the Matroska packet procedure and DefraDB document genesis. The two comparisons use the same preceding compiler. One selects the first byte-view proof and the other selects the released proof. Each cell runs stock, selected, selected, stock with a single Lean worker.

The public source preparation restores the first experimental compiler by applying its original Git patch to the preceding public source tree. Build the three issuers once with Lean 4.19, Clang 18 and Valgrind. The default runs the released proof on `byte_trim_end`; the complete historical cohort has 48 compiler invocations. Each invocation saves its guest instructions, generated C size and compiled object size. The runner checks the treatment’s original C and object equality and accepts `--artifacts DIR` to retain the actual outputs.

```sh
python3 benchmarks/studies/core/byte_view_exports/run.py prepare
./benchmarks/bench study core-byte-view-export-instructions
./benchmarks/bench study core-byte-view-export-instructions -- --all --workers 4
```

[Original ABBA fields](originals.json.gz) · [Runtime instruction studies](../../stdlib/byte_suffix/)
