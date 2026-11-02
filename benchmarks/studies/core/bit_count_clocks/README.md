# Bit-count export clocks

These are three separate four-arm studies of real exported calls. Each study has two C compilers, four input banks and three entry offsets, giving 24 cells. The original clock used all 24 four-arm launch orders twice per cell. The C++ control uses Clang++ 18 or G++ 13. Each of its 4,608 measured children executed 1,048,576 calls. Another 96 children warmed the 256-input banks.

| Study | Actual intervention and timed call |
| --- | --- |
| `core-ebml-shift-prototype-clock` | The unchanged Matroska `ebml_float_bits` source converts a 64-bit unsigned integer to nearest-even binary64 bits. The initial compiler rewrites its shift-to-zero exponent loop under both Clang and GCC. |
| `core-ebml-shift-selection-clock` | The selected compiler keeps GCC's scalar loop on x86-64. Clang receives the bit-length expression. Rust and C++ use native numeric casts on the same small, wide, tie and mixed integers. |
| `core-bounded-unary-bit-count-clock` | Each checked compiler uses its own `bits_unary_bounded` source. The earlier reader scans bits, while the selected reader masks the first byte, scans bounded big-endian words and checks the tail. The clock checks successful zero counts and refused outputs across short, long, truncated and mixed inputs. |

Each program uses its original C clock, actual independent Rust/C++ control and link script. The exported entry starts at byte 0, 16 or 32 modulo 64. The unary clock checks every returned count and refusal sentinel in its selected bank before starting its timer. The Matroska controls also run the original 8,506-value integer-derived oracle when their products are built. The native elapsed field includes calls, bank selection and the caller's digest accumulation.

## Run

Linux x86-64, Rust 1.95.0, Clang 18, GCC 13 and a GNU-compatible linker are required. The default runs two cells at residue 16, one with each host C compiler. It selects four balanced orders from each original schedule and runs 65,536 calls per child. `--all` selects the full original schedule. `--all --quick` exercises every cell with the shorter schedule.

```sh
export RUSTC="$(rustup which --toolchain 1.95.0 rustc)"
./benchmarks/bench study core-ebml-shift-prototype-clock
./benchmarks/bench study core-ebml-shift-selection-clock
./benchmarks/bench study core-bounded-unary-bit-count-clock
./benchmarks/bench study core-ebml-shift-selection-clock -- --all --cpu 34 --output /tmp/ebml-cells.json
./benchmarks/bench study core-bounded-unary-bit-count-clock -- --compiler shipping --all --cpu 34 --output /tmp/unary-cells.json
```

Use `--cell clang-18-wide-16` to select a particular original cell, `--check-only` for the complete untimed bank checks, and `--archived-only` to regrade all original arm medians, paired quartiles and timed and warm digests. `--cpu` selects an allowed Linux CPU. Fresh samples record their PID, checked digest and sibling activity outside the timer.

## Source and programs

The public historical role recompiles five original checked C units and the original controls. Its source inputs at public `5599f28be` and `80025b367` reproduce the relevant private parent and release sources. The actual archived native-study parent and final merge compiler reissued the prior and selected Matroska and unary units exactly. The author retained the measured products for the initial bit-count-only and unconditional shift-loop candidates. Their intermediate compiler executables were overwritten. The unconditional Matroska unit selects the fast branch of the final unit without its GCC guard.

All 72 historical executables relinked byte for byte on Linux, including their complete executable sections, timed symbol bytes and original addresses. The unary assertions contain the original clock source filename, which the builder restores with a macro prefix map. `--compiler shipping` compares `b5df8260c` and `c6014b6e7` on the common Matroska source and each compiler's own standard unary reader. The unified Matroska input omits the obsolete storage import. `--before-core` and `--after-core` accept already-built matching issuers.

The 13,824 original timed rows and 288 warm rows reconcile to all 288 published per-arm medians and 216 paired statistics. The prototype improved all 12 original Clang cells. Under GCC it improved four, regressed six and crossed parity in two. The final GCC candidate and parent have identical executable sections at all three placements, and all 12 of their original paired interquartile ranges crossed one. All 24 original bounded unary ranges favored the candidate. [Original compiler and workload study](../../../../core/bench/optimizer/bit-counts/README.md)

On a Xeon Platinum 8573C, the three complete historical schedules ran on both the original executables and the byte-identical rebuilds. The two distinct shipping operations ran another 9,216 timed children. All 48 shipping post/pre interquartile ranges included one. At entry residue 16, the Clang-built shipping Matroska call took 2.53 times the paired Clang++ time on wide integers and 2.62 times on ties. Against Rust the ratios were 2.49 and 2.66. The shipping unary reader ranged from 0.95 to 1.05 times C++ on short and long runs and 1.04 to 1.24 times C++ on truncated inputs. [Linux qualification and all per-cell medians](qualification-linux.json) · [Existing unsigned conversion issue #109](https://github.com/vive-code-lang/vive/issues/109)

The three normal commands took 1.64–2.26 seconds with empty product caches and 0.22–0.36 seconds with prepared products. The raw fresh children, link layouts and rebuilt programs are retained in the source-host workdir payload `core-bit-count-clocks-linux`. The qualification records observed sibling activity for each expanded cohort.
