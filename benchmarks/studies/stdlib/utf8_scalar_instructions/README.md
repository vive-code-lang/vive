# Scalar UTF-8 scan and owned-copy instructions

The original table contains 48 inputs and three separately linked programs. It covers 4,096 and 65,536 bytes, aligned and one-byte-shifted input, six UTF-8 shapes and two operations. Vive uses the checked `b60d77bb` client issued by `c6a2bfdc`. Rust 1.88 validates a borrowed slice before constructing a `String`. Clang++ 18 uses ICU 74.2's `U8_NEXT` and constructs a `std::string`. All three expose the same marked scan and owned-copy symbols. [Original client](https://github.com/vive-code-lang/vive/blob/b60d77bb06b82b337850a6bd7fe581f95ff3c23c/core/bench/utf8/client.vive) · [Rust control](https://github.com/vive-code-lang/vive/blob/b60d77bb06b82b337850a6bd7fe581f95ff3c23c/core/bench/utf8/cost.rs) · [ICU control](https://github.com/vive-code-lang/vive/blob/b60d77bb06b82b337850a6bd7fe581f95ff3c23c/core/bench/utf8/cost.cpp)

The six inputs are ASCII, repeated two-byte scalars, mixed scalars, an invalid last byte, a truncated final four-byte scalar and an invalid first byte. Scan returns the valid prefix and the malformed sequence length. On valid input, owned copy constructs the string, queries its length, emptiness and middle scalar boundary, and copies the bytes to destination offset one. A refusal leaves the destination and result sentinel untouched. The count covers one marked exported call. Buffer allocation and filling in the driver, its output digest, and Python validation are outside that count. Owned string construction and release inside the exported call are included. [Original driver](https://github.com/vive-code-lang/vive/blob/b60d77bb06b82b337850a6bd7fe581f95ff3c23c/core/bench/utf8/cost-driver.c) · [Original measurement operator](https://github.com/vive-code-lang/vive/blob/b60d77bb06b82b337850a6bd7fe581f95ff3c23c/core/bench/utf8/cost.py)

The saved profiles report 59,451 Vive, 28,732 Rust and 458,771 ICU guest instructions for the aligned 65,536-byte ASCII scan. The aligned mixed scan reports 708,679, 704,559 and 532,499. These are instruction counts for the original scoped calls. The native 256-byte scalar cases and the iterator's whole and inner marks have separate receivers. [Published 48-row table](https://github.com/vive-code-lang/vive/blob/784233243753a3ce0452e338438cf7584b028811/core/bench/utf8/results/instructions.tsv) · [Original Callgrind traces and correctness controls](original.json.gz)

Use a Linux x86-64 host with the `x86-64-v3` target, Lean 4.19, Rust 1.88, Clang and Clang++ 18, ICU 74.2 headers, pkg-config and Valgrind Callgrind for the fresh counters. Point `RUSTC` at the matching Rust executable when the default Rust toolchain differs. The normal receiver builds the products on first use. The standalone preparation command also supports staging from Git on a separate developer host with `--stage-only`.

```sh
export RUSTC="$(rustup which --toolchain 1.88.0 rustc)"
python3 benchmarks/studies/stdlib/utf8_scalar_instructions/prepare.py \
  --repo . --cache /tmp/utf8-scalar

./benchmarks/bench study stdlib-utf8-scalar-instructions \
  --cache /tmp/utf8-scalar --artifacts /tmp/utf8-scalar-quick

./benchmarks/bench study stdlib-utf8-scalar-instructions \
  --cache /tmp/utf8-scalar --full --artifacts /tmp/utf8-scalar-full

./benchmarks/bench study stdlib-utf8-scalar-original-instructions \
  --cache /tmp/utf8-scalar --artifacts /tmp/utf8-scalar-recorded
```

The quick selection measures a valid, aligned 4,096-byte mixed scan and a refused, shifted 65,536-byte truncated copy in all three programs. The full selection runs the original 144 marked calls and 432 uninstrumented controls, including the 0-, 1-, 7- and 16-byte inputs. A second uninstrumented client checks the complete source, destination, status and result word against a Python Unicode oracle. `--check-only` runs these checks without collecting new instructions. The original-instructions selector reads each preserved Callgrind total and PID, checks the 48-row published table and recomputes all 432 output digests using Python. It runs with the source history on any host supported by the benchmark launcher.

A clean source build on an Intel Xeon Platinum 8573C reproduced all 144 original instruction counts and passed all 432 complete output checks. The fresh scan and owned-copy generated C files matched the retained originals byte-for-byte at 10,775 and 19,955 bytes. On CPU 16 the complete command took 30.778 seconds, the six-profile default took 1.378 seconds and the original-trace regrade took 0.144 seconds. These command durations include validation and profiler process startup. [Qualification](qualification.json) · [Fresh source-built counts](source-built.json.gz)
