# Prepared clone instructions

`stdlib-prepared-clone-instructions` counts one clone into an existing destination. The original C driver starts Callgrind at the clone callback after allocating and populating both inputs. It stops the counter before folding every destination and source element into the independently checked digest. Both checked editions use the original `8cb65a788` compiler. Rust uses `clone_from_slice`, and Clang++ builds the independent C++ control. [Original producer](../../../../core/bench/clone-from-slice/perf.py) · [C driver](../../../../core/bench/clone-from-slice/cost.c)

The bounded entry runs a short word and reused-owner clone with each source treatment and control. The full entry counts 72 children covering empty, short, whole and interior destinations for words, reused boxes and replaced boxes. The whole inputs contain 65,536 words or 4,096 boxes. Both use the original first link order and one call per child.

```sh
./benchmarks/bench study stdlib-prepared-clone-instructions
./benchmarks/bench study stdlib-prepared-clone-instructions -- --full
```

The earlier and final acquisition stages contain 144 observations. The cursor's earlier source is `fa1e46969`, the mutable child's earlier source is `24cfc7180`, and both final receipts name `8edc62da0`. The checked C bodies, all three linked text sections and all 36 instruction/digest cells agree between the earlier and final stages of each treatment. The public reissue uses the measured inputs from `24cfc7180` and reproduced every original count and digest. The bounded and full source-built commands took 3.20 and 16.43 seconds on the Xeon Platinum 8573C. All six fresh text sections retained their original extent. Their bytes differ at references to read-only data, including the driver’s source-path assertion strings. The four checked word and owner exports disassemble identically to their retained originals. The source package uses Lean 4.19.0, Clang and Clang++ 18.1.3, Rust 1.88.0 and Valgrind 3.22 on Linux x86-64. [Original profiles and complete digest oracles](original-instructions.json)

On a whole 4,096-box reuse, the cursor used 110,632 guest instructions, the mutable child 77,865, Rust 18,463 and C++ 20,504. Replacing the boxes exercises their allocation and release. That whole call used 717,827, 652,294, 676,004 and 693,944 instructions respectively. The word case also illustrates why this counter cannot determine elapsed time. The mutable child used 45,213 instructions to copy 65,536 words while Rust used 524,288, but the separately paired elapsed measurements favored Rust on the same input. [Source-built instruction observations](instruction-qualification-linux.json) · [Paired clone clocks](README.md)
