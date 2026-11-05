# Nested mutable slice rotation

The pre- and post-unification compilers emitted byte-identical word and owning objects for the original nested rotation. Their complete linked counter clients and elapsed clients were also byte-identical. On an Intel Xeon Platinum 8573C, all 32 marked operation counts matched between compilers, and none of the six timed inputs had a repeatable 5% pre/post change. [Raw comparisons](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/stdlib/nested-rotation.json.gz)

The historical source at `58982583e` reproduced both original C exports, all 64 instruction counts and all 64 output lines. Each line is a digest of the entire resulting buffer. The outer split and the rotation of its right child are inside the marker. Allocation, draining and the independent result check are outside. The warm default ran eight marked calls in 0.51 s. The full historical and four-arm grids took 3.04 s and 6.10 s. [Replay commands](../../studies/stdlib/nested_rotation/README.md)

## Rotating the 49,152-resident child

The following ranges give the two seed medians in microseconds. Each seed ran 20 paired blocks per input, with eight measured calls after one warmup. All 240 blocks had an idle SMT sibling. The prefix held 16,384 residents throughout.

| Input | Post-unification Vive | Clang++ | Rust 1.88 | Checked half swap |
| --- | ---: | ---: | ---: | ---: |
| Words, left one | 13.34–13.35 | 6.81 | 6.81 | |
| Owners, left one | 28.56–28.58 | 78.23–78.65 | 16.21–16.35 | |
| Words, right one | 13.36 | 6.24 | 6.23 | |
| Owners, right one | 28.54–28.62 | 80.85–81.03 | 15.17–15.22 | |
| Words, left half | 13.63–13.64 | 7.38 | 6.85 | 6.83–6.84 |
| Owners, left half | 29.36–29.44 | 32.84–32.85 | 15.48–15.54 | 15.47–15.56 |

Vive reverses the two parts separately and then reverses the whole child. For a one-element shift, the four comparisons against Rust and the two word comparisons against Clang++ crossed the paired 5% threshold in both seeds. Rust's word left shift took 393,290 guest instructions while its right shift took 36,979. The retained Callgrind frames put the difference in glibc's overlapping move. Actual time for the two directions was 6.81 and 6.23 µs. [Short-distance rotation investigation #96](https://github.com/vive-code-lang/vive/issues/96)

For an equal-half rotation, the checked intervention exchanges each resident with the corresponding resident in the opposite half. All eight word/owner and left/right instruction probes at the two sizes returned the original digests. The larger word case fell from 86,130 to 33,826 guest instructions, and the owning case from 184,439 to 73,793. Elapsed time fell to the range measured for Rust. The standing half-turn gaps were against Rust on both resident types and against Clang++ on words. [Range algorithm investigation #145](https://github.com/vive-code-lang/vive/issues/145)

Four 4,096-resident Rust counts depended on the length of the executable name passed to the process. In 110 launches of the retained and reissued programs, names of 34–56 bytes reproduced the original counts, while names of 57–72 bytes reduced those four counts by 48. Their output bytes and the equal-half control stayed constant. The runner reproduces the original 56-byte argument. [Original counters and outputs](../../studies/stdlib/nested_rotation/original.json.gz)
