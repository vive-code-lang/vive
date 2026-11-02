# Historical text operations

The default measures strict UTF-16 decoding of 4,096 ASCII code units. It runs the original Vive and Rust providers, measures the complete export and the outlined decoder, and compares the decoder's independent count with the call edge inside the full export. Other families cover UTF-16 lossy decoding and borrowed encoding, ASCII queries and case conversion, whitespace and line traversal, Unicode trimming, ASCII match and split cursors, storage capacity, indexed edits, and replacement of a borrowed range.

Use x86-64-v3 Linux, Lean 4.19, Clang 18, Rust 1.88 and Valgrind with headers. The source build uses the public Vive history, shared native-suite fixtures, and the retained source changes for the original trials. Use `--repo DIR` if the historical Git objects are in a separate clone. A missing `.olean` output triggers one incremental Lake retry. Pass the same `--cache DIR` to this study and `stdlib-prepared-string-operations` to reuse overlapping compiler builds.

```sh
export RUSTC="$(rustup which --toolchain 1.88.0 rustc)"
./benchmarks/bench study stdlib-text-source-history
./benchmarks/bench study stdlib-text-source-history -- --family range-edit-cpp --case 6554-4-0
./benchmarks/bench study stdlib-text-source-history -- --family utf16 --scope operation --arm rust --all --out /tmp/utf16-marks
./benchmarks/bench study stdlib-text-source-history -- --list
```

The 48 source treatments have 4,211 measured calls and 194 distinct complete expected outputs. Matching executables, arguments, launch-name lengths, and marks leaves 3,975 distinct calls. All 236 repeats have the same original count. `--all` selects 1,063 observations in the representative treatments. `--all --all-stages` includes each original stage. `--stage NAME` selects a producer directory shown by `--list`. `--jobs N` and `--build-jobs N` parallelize independent measurements and builds. `--check-only` compares the complete outputs without collecting instructions. `--out DIR` retains each actual output and raw profile. Use `--original-programs DIR` or `--original-traces DIR` to compare directly with restored packets.

The original standalone cost scripts set `LD_BIND_NOW=1` before measuring the Vive and Rust exports. The suite uses the same setting so dynamic symbol resolution finishes before the measured call. Restoring it reproduced 826 historical counts that differed with lazy binding. In total, 4,188 of the 4,211 reissued counts matched their archived values. The remaining differences are recorded by operation and host function in the qualification. [Original UTF-16 measurement operator](https://github.com/vive-code-lang/vive/blob/30b3e9a40/core/bench/utf16/cost.py)

The two ASCII cursor panels use the same executable as the prepared-string study. They repeat 252 operations at a different launch-name length with matching counts and outputs, and add 27 forward match-index observations.

For stand-alone providers, the C client checks the numeric witness after the marked call. Each whole/operation pair is counted independently and checked against its original call edge. The edited string programs compare the complete destination and retained capacity, including unwritten bytes. The Clang++ arms separately measure byte-oriented and UTF-8-boundary-checked replacement. Their 12 original C81 observations also occur in the earlier Clang++ replacement panel, with identical inputs, outputs and counts. The later 18-cell panel times Vive alongside the two C++ controls. [Borrowed range edit issue](https://github.com/vive-code-lang/vive/issues/180)

The original `is_ascii` case on 65,536 bytes uses 47,202 Vive instructions and 22,543 Rust instructions inside the query. The whole exports use 1,215,836 and 80,014 respectively. The Vive export builds two owned strings, while Rust validates and borrows both inputs. Run `--family ascii-query --case 65536-0-0` to inspect both boundaries. [Owning construction](https://github.com/vive-code-lang/vive/issues/100) · [ASCII query](https://github.com/vive-code-lang/vive/issues/178)

On the Xeon, the normal four-mark default took 1.12 seconds with a warm cache. The first run took 230.9 seconds, including the Lean compiler build on four hardware threads. Replaying all 4,211 source-built marks took 182.3 seconds on eight threads. The representative output check took 1.04 seconds.

The module's four-arm native text benchmarks compare the frozen pre- and post-unification compilers with Clang++ and Rust. This source study reproduces the earlier implementation and compiler treatments and their original measurement boundaries. [Four-arm text counters](../run.py) · [Historical qualification](qualification.json)
