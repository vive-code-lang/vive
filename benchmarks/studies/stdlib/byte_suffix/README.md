# Trailing-byte scan

Two packets exercise the original `byte_trim_end` study. A D-10 packet contains 28,809 trailing zero bytes out of 150,000. The 5,986-byte interframe packet ends in a nonzero byte. The routine returns the retained prefix length and borrows the input. The native suite runs the two frozen Core issuers and the original independent Clang++ and Rust word scanners.

```sh
./benchmarks/bench run byte-trim-d10-suffix byte-trim-ordinary-packet
```

The Linux instruction studies use 64 calls per marked interval and exclude file I/O and fixture preparation. The comparator study retains the original Clang++ reverse iterator, Rust reverse iterator, and both eight-byte word scans. The bounds study isolates the original wide and scalar load checks. The loop study compares the public loop with the split latch under the preceding and proof-enabled compilers. Each checked program also runs the original 35,376-case guarded-memory client.

With Lean 4.19, Clang 18, Rust and Valgrind installed, prepare the products once and run any study. Passing portable `bench prepare` inputs to `prepare --prepared DIR` also counts the pre- and post-unification products.

```sh
python3 benchmarks/studies/stdlib/byte_suffix/run.py prepare
./benchmarks/bench study stdlib-byte-suffix-instructions
./benchmarks/bench study stdlib-byte-suffix-bounds
./benchmarks/bench study stdlib-byte-suffix-loop
./benchmarks/bench study stdlib-byte-suffix-instructions -- --all
```

The ordinary packet exercises one data-byte comparison. In the matched Linux diagnosis, inserting the two public range checks and the overlap check into the same Clang++ scanner reduced the median Vive/C++ ratios from 1.303 and 1.376 to 1.100 and 1.027. The direct language controls receive valid, disjoint pointers from the harness. The original long-packet instruction study separately attributes costs inside the loop. [Checked byte-window profile](https://github.com/vive-code-lang/vive/issues/131)

To rebuild the argument-check control, use the same compiler, portable input and native build directories as the normal run.

```sh
python3 benchmarks/studies/stdlib/byte_suffix/abi_control.py /tmp/byte-inputs /tmp/byte-control
./benchmarks/bench run byte-trim-ordinary-packet --built /tmp/byte-build \
  --variant guarded /tmp/byte-control/guarded.so --seed 902941
```

[Native leaf and fixtures](../../../cases/stdlib/primitives/std_byte_trim_end/) · [Retained original counter fields](originals.json.gz) · [Whole-compiler byte-view proof](../../core/byte_view_exports/) · [Registered FFmpeg receive](../../ffmpeg/bsf_receivers/)
