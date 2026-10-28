# Prebuilt slice queries against C++ and Rust

On 65,536 words, Vive matched a half-length prefix in 16.5 or 22.0 µs, depending on link order. C++20 and Rust took about 4.4 µs in either order. For separately allocated two-word owners, the same Vive query took 0.99–1.01× C++ time. Finding the last owning key took 0.51× C++ time, while sorting checks took 1.41–1.44× C++ time. [Vive and C++ quartiles](results/three-way-cpp.tsv) · [Vive and Rust quartiles](results/three-way-rust.tsv)

The table gives median paired Vive time divided by the named baseline. The first number links the clock first and the second links the kernel first. Both use the same repeated hot query on prebuilt inputs.

| Query | Words / Rust | Words / C++ | Owners / Rust | Owners / C++ |
| --- | ---: | ---: | ---: | ---: |
| Constant return | 0.994 / 0.936 | 0.771 / 0.759 | 1.016 / 1.196 | 1.099 / 1.021 |
| Find last key | 2.236 / 2.220 | 1.392 / 1.487 | 0.467 / 0.537 | 0.509 / 0.509 |
| Matching prefix | 3.753 / 4.995 | 3.753 / 4.994 | 0.995 / 0.998 | 1.009 / 0.993 |
| Matching suffix | 3.751 / 3.749 | 3.748 / 3.746 | 0.998 / 0.989 | 1.012 / 0.986 |
| Last prefix key differs | 3.751 / 4.997 | 3.752 / 4.997 | 0.984 / 1.006 | 1.003 / 0.990 |
| Strip matching prefix | 4.373 / 3.752 | 4.372 / 3.750 | 1.009 / 0.959 | 0.985 / 0.986 |
| Ascending order | 3.033 / 1.540 | 1.981 / 1.005 | 1.435 / 1.455 | 1.414 / 1.435 |
| Final inversion | 3.028 / 1.542 | 1.982 / 1.001 | 1.470 / 1.442 | 1.428 / 1.423 |

A common C driver constructs each input before its monotonic clock starts and destroys both after timing. C++ uses standard algorithms on spans and returns an anchored subspan for a successful strip. Its 16-byte owner holds two independent 64-bit words per element. Both compilers passed 1,152 matched executions and 96 zero-allocation query histories each. All heap blocks were freed in twelve additional C++ Memcheck runs. [C++ fixture](stock.cpp) · [Query allocation counts](results/three-way-allocations.tsv)

Each of 64 cells used all six permutations of the three arms. Of 467 attempted triples, 384 passed admission with 1,152 children, at least 99.66% CPU/wall and zero sibling ticks. The clock targeted 175 ms and used seed 807841. The timed build used Clang 18.1.3 with libstdc++, Rust 1.88.0 and x86-64-v3. GCC 13.3 ran the separate functional controls. The measured source was `1c3a37ccba02467c3d2d254ca381c51488294bf9`. Remapping diagnostic source paths reproduced all eight complete Vive and Rust executables previously timed at `d5196080ccd0556ea173379bc9b02d5791e79a10` in both link orders. [Original two-arm study](README.md) · [Full-lifecycle study](../README.md)

Callgrind recorded 262,167 instructions inside the Vive matching word-prefix query, 34,874 in Rust and 35,677 in C++. Both stock queries reached the system range comparison under Valgrind. The checked Vive worker reads one word pair per iteration. Instruction counts are separate from elapsed measurements. [Instruction counts](results/three-way-instructions.tsv)
