# Both-end deque allocations and ownership

The original experiment compares an ordinary checked two-buffer deque prototype, Vive’s bitmap-backed ring, Rust `VecDeque` and C++ `std::deque`. Each program constructs the container, pushes words or separately owned two-word payloads, follows the same pop schedule and explicitly destroys the remaining elements in logical front-to-back order. Both Vive programs use Core issuer `941042fba`. [Two-buffer source](source/deque.vive) · [Checked ring source](https://github.com/vive-code-lang/vive/blob/941042fba85e33f7236c38ab817157e5b30e6892/core/std/owned_deque.vive) · [Rust control](source/performance/controls.rs) · [C++ control](source/performance/controls.cpp)

| Mode | Operations |
| ---: | --- |
| 0 | Push at the back, then drain from the front. |
| 1 | Push at the back and drain 256 from the front after each 256 pushes. |
| 2 | Push at the back and pop from the front after each push beyond 1,024. |
| 3 | Halfway through the pushes, consume the oldest quarter. Push the remainder, then destroy the live tail at close. |
| 4 | Push at the back, then alternate front and back pops starting at the front. |
| 5 | Alternate back and front pushes, then alternate front and back pops starting at the front. |

The allocator records allocation, free and resize calls, total requested bytes and peak live requested bytes. The logical observations record both backing capacities at construction, peak and close, the live count at close and the number of pop attempts that required zero allocations or resizes. The C++ control reports capacity as unavailable. The independent oracle checks the complete output digest and every original owner ID in release order. The native audit excludes its six-word phase markers from requested bytes and allocation counts. [Allocator observer](source/performance/audit.c) · [Native allocator hooks](source/performance/native-hooks.h) · [Logical oracle](source/performance/oracle.py)

## Run

The default covers the empty lifecycle and all six schedules at 1,025 entries for both payload types and all four providers. That gives 56 fresh records, including both the 256-element batch drain and the 1,024-element sliding window. The full replay uses all 21 original sizes from 0 through 65,536. The source-built clients require Linux, Lean 4.19.0, Clang/Clang++ 18 with compiler-rt and Rust 1.95.0. Use `--core DIR` for an existing source-built 941 Core tree or `--products DIR` for its prepared programs.

```sh
./benchmarks/bench study stdlib-two-buffer-deque-heap -- --cache "$CACHE"
./benchmarks/bench study stdlib-two-buffer-deque-heap -- --cache "$CACHE" --full --out "$WORK/full.json.gz"
./benchmarks/bench study stdlib-two-buffer-deque-heap -- --regrade --out "$WORK/original.json.gz"
```

The regrade reads all 1,008 captured child outputs and checks their ten fields against the original table. It restores each owning child’s recorded release sequence from the shared order for that size and mode. The live runner saves the same complete rows and orders with `--out`. [Original allocation table](history/allocations.tsv) · [Original child observations](history/observations.json.gz)

## Xeon qualification

The fresh source-built programs reproduced all 10,080 historical fields, including 756 C++ capacity fields recorded as unavailable. They checked 1,765,560 owner IDs and 3,090,520 allocation-free pop attempts. The original validation program also passed 312 Core reference calls, 1,008 ordinary native calls, 756 fail-stop ASan/UBSan calls and 1,008 allocator calls. Those four counts exclude the 76 preparation commands. The sanitizer roles are the two checked providers and C++. [Fresh observations and program comparisons](results/linux.json.gz)

All eight generated C units matched the original units in the new cache directory. Six complete ELF programs matched there. Changing only the native build output directory to the recorded path reproduced all 22 original ELF programs byte for byte, including the eight allocator programs and six sanitizer programs. [Both build locations](results/linux.json.gz)

| Peak live requested bytes at 65,536 entries | Two buffers | Checked ring | Rust | C++ |
| --- | ---: | ---: | ---: | ---: |
| Words, back pushes and alternating pops | 786,432 | 589,824 | 524,288 | 545,264 |
| Words, alternating pushes and pops | 524,288 | 589,824 | 524,288 | 535,024 |
| Owners, consume a quarter and close the live tail | 2,359,296 | 1,900,544 | 1,835,008 | 2,007,240 |

For words, one-sided insertion left the prototype with capacities of 32,768 and 65,536. Alternating insertions used 32,768 on each side. The ring’s 65,536 extra bytes over Rust correspond to one occupancy byte per dense slot. The owning close returned all 49,152 live tail IDs in forward order in every arm. [Dense deque occupancy issue #170](https://github.com/vive-code-lang/vive/issues/170)

With the historical issuer ready, the first 56-row command built its native programs and ran in 6.026 seconds. Two prepared commands took 0.219 and 0.214 seconds. The 1,008-row live command took 1.762 seconds and the original-output regrade took 0.639 seconds. The earlier elapsed study used a separate set of four ordinary clients, 192 calibration children and 2,304 timed children. The four 4,096-entry FIFO workloads also have their own receiver. [FIFO study](../../runtime/README.md)
