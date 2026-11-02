# Checked word narrowing

`./benchmarks/bench study core-word-narrow-worklist` runs the original native Lean timer on a 32-slot invalidation chain and the PNG CRC procedure. The timer loads and checks each program before calling `WordNarrow.select`. It counts the selected slots after each call. The first build needs Lean 4.19.0 and the repository’s Git history.

```sh
./benchmarks/bench study core-word-narrow-worklist -- --check-only
./benchmarks/bench study core-word-narrow-worklist -- --full --report /tmp/word-pass.json
./benchmarks/bench study core-word-narrow-worklist -- --case invalid-128 --instructions
./benchmarks/bench study core-word-narrow-worklist -- --compare-small --full
```

The original first solver repeatedly checks all candidate locals. The worklist indexes definitions and uses, visits the users of each removed slot, then validates the surviving slots. Both use the integer compiler at `674f45952` with the original entry-history theorem. The source patches restore the recorded first and worklist modules from the public `074e509326` file. The pre- and post-unification actors call the corresponding passes in `b5df8260c` and `c6014b6e7`.

| Input | Checked procedure | Calls per original child |
| --- | --- | ---: |
| Cold 128-slot program | `narrow` | 60,000 |
| Unrelated and valid 128-slot programs | `narrow` | 200 |
| Invalid 32-, 64-, and 128-slot chains | `narrow` | 80, 12, 2 |
| FFmpeg PNG CRC | `png_file_crc` | 2,400 |
| Core bit reader | `bits_unary_continue` | 1,800 |

The full run retains 16 paired blocks and one warm-up per input for each compiler pair. The default runs three blocks at one eighth of the original call counts. Each invocation checks the selected-slot count, instruction count and local count against the recorded procedure. `--instructions` counts Valgrind Callgrind Ir inside the native planning function. The elapsed timer also includes the scoring loop and result-list length. The executable, generated Lean C, source modules and restored input programs remain under `--cache`.

`--compare-small` builds a post-unification source control that uses the original proof-producing rescan for procedures of at most 16 instructions. It runs both post-unification issuers on the same checked inputs. For emitted rolling-word throughput, run the separate native `opt-narrow-rolling` case with the Clang++ and Rust baselines.

[Original pass cells](../../../../core/bench/optimizer/word-narrow/pass-cells.tsv) · [Two-seed Xeon results and control](../../../results/2026-11-02-history/evidence/optimizer/word-narrow-worklist.md)

[Short-procedure setup cost](https://github.com/vive-code-lang/vive/issues/253)
