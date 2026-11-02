# Checked cleanup and reader footprints

Run these studies on Linux with Lean 4.19, Clang, GNU binutils and tiktoken 0.12.0. The default runs build the original checked procedures and exercise a small set of independent resource histories. Choose a fresh output directory to keep the emitted Core, generated C, linked programs and observed outputs.

```sh
./benchmarks/bench study surface-failure-policy-costs --artifacts /tmp/vive-policy
./benchmarks/bench study surface-temporary-word-footprints --artifacts /tmp/vive-temporaries
./benchmarks/bench study surface-reader-loop-costs --artifacts /tmp/vive-reader
./benchmarks/bench study surface-reader-terminal-footprints --artifacts /tmp/vive-terminals
```

The policy study measures source tokens, expanded syntax, emitted Core/C, and the linked O2 executable. The temporary-word study compares normal and temporary-word lowering against the handwritten Core controls. Both include replacement and preservation of a cleanup error. The reader studies execute the original simultaneous read/close failure on the physical provider and report the linked executable, its `.text` section, the exported function and its dynamic dependencies.

Add `--original` to qualify the complete histories. The failure-policy account reissues twelve products in each of its two editions. The reader cleanup account compares sixteen products across keep/replace, inline/shared and run/early. The terminal-sharing account compares twenty-four products and qualifies the narrowing, shadowing, nested-return and wrong-break controls. The temporary-word selector also reissues the two shared Surface clients and executes the full original-provider corpus on every product.

The studies retrieve source by its public Git revision and cache the three Core tools under the revision's Core Git tree. Supply `--cache DIR` to share compiled tools across runs, `--sources DIR` to reuse clean Git views named by eight-character revision, and `--clang PROGRAM` to select the original compiler. The full reader and failure-policy accounts accept `--qualified DIR` to remeasure complete existing original products. The published ELF sizes use Arch Linux Clang 18.1.8, GCC 14.2.1 system libraries and binutils 2.43. Other toolchains retain their own observed values and the field-by-field comparison.

Two source-only studies run the original accounting scripts on their checked revisions. The first charges the shared nested-cleanup provider to each treatment. The second rechecks the actual dependency replies and uncached source costs for one, two and eight outcome clients. Add `--original` to recount their preceding editions as well.

```sh
./benchmarks/bench study surface-nested-cleanup-source
./benchmarks/bench study surface-module-outcome-context
```
