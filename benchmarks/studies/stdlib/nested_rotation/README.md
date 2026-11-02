# Nested mutable slice rotation

The client fills a buffer with the words 1 through `n`, either inline or in one allocation per word. It starts the counter, splits the buffer at `outer`, rotates the right child, and stops the counter. It then drains the whole buffer and checks its digest against a separately constructed permutation. Rust uses `split_at_mut` and `rotate_left` or `rotate_right`. The four-arm comparison uses the same input and marker for the checked compilers and the Clang++ `std::span`/`std::rotate` control.

```sh
./benchmarks/bench study stdlib-nested-rotation-instructions
./benchmarks/bench study stdlib-nested-rotation-instructions --full
./benchmarks/bench study stdlib-nested-rotation-instructions --shipping --full
./benchmarks/bench study stdlib-nested-rotation-instructions --half-control --full
./benchmarks/bench study stdlib-nested-rotation-instructions --regrade
```

The default runs four original inputs with Vive and Rust. The full historical grid covers 4,096 words or owners at the root and 65,536 with a 16,384-resident prefix. It rotates the child by zero, one, half its length and one less than its length, in both directions. `--regrade` reconstructs each original digest directly. The client launch matches the original Rust argument allocation. `--placement build` runs the same binary with its build path so that effect can be inspected.

Use Linux x86-64 with Valgrind, Rust 1.88.0, Clang 18 and the repository's Lean 4.19 toolchain. `--cache DIR` retains the source-built issuers and linked clients. `--artifacts DIR` keeps every raw profile, output and result. A prepared compiler can be supplied with `--issuer historical=CORE`, `--issuer before=CORE` or `--issuer after=CORE`. The libraries and original client still come from the public source pins.

For elapsed time, the client performs one warmup, then measures the same split and rotation around each of eight calls in the command below. It checks the complete returned digest after every call. The default elapsed comparison covers six 49,152-resident inputs, with a checked pairwise half swap as a fifth arm on the two equal-half cases. Choose an idle physical CPU and its SMT sibling for `--cpu` and `--sibling`. Every sample and the sibling activity are saved. [Measured results](../../../results/2026-11-02-history/nested-rotation.md)

```sh
./benchmarks/bench study stdlib-nested-rotation-instructions --elapsed \
    --blocks 20 --calls 8 --cpu 80 --sibling 81 --seed 20261102 --artifacts /tmp/rotation-clock
```
