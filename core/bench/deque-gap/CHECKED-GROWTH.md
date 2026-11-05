# Historical sparse growth measurements

These measurements used an algorithm-specific C replacement for the checked
Vive procedure. That replacement has been removed. The data remain evidence of
the named historical compilers, not current ordinary-Vive performance or
completion of the native-Vive migration.

Vive `a681833` implements sparse gap creation with a checked procedure. Its native matcher recognizes the complete descending move loop after reserve. For all three clients, Clang emitted the same machine instructions as it did for the Core opcode in `cd8f9ab`. The isolated comparison used the application object’s `.text` section.

The table gives paired median elapsed times. Brackets show the inclusive interquartile range for Vive against the previous version. Each observation covers four complete lifecycles. All 24 four-language orders ran once per workload, with matching digests in each block. All 72 allocation audits balanced.

| Workload | Elements | Head | Vive/previous | Vive/Rust | Vive/C++ |
| --- | ---: | ---: | ---: | ---: | ---: |
| Repeated growth | 4,096 | — | 1.007 [0.994, 1.042] | 1.081 | 1.010 |
| Repeated growth | 65,536 | — | 0.997 [0.953, 1.029] | 1.099 | 0.970 |
| Owned pairs | 4,096 | 0 | 0.997 [0.919, 1.053] | 1.098 | 1.079 |
| Owned pairs | 4,096 | ¼ | 0.992 [0.971, 1.015] | 1.138 | 1.206 |
| Owned pairs | 4,096 | ½ | 0.991 [0.957, 1.001] | 1.110 | 1.266 |
| Owned pairs | 4,096 | ¾ | 1.001 [0.985, 1.045] | 1.157 | 1.196 |
| Owned pairs | 65,536 | 0 | 1.009 [0.982, 1.033] | 1.108 | 1.167 |
| Owned pairs | 65,536 | ¼ | 0.985 [0.944, 1.029] | 1.161 | 0.967 |
| Owned pairs | 65,536 | ½ | 1.006 [0.938, 1.044] | 1.126 | 1.057 |
| Owned pairs | 65,536 | ¾ | 1.002 [0.950, 1.037] | 1.167 | 1.046 |
| Words | 4,096 | 0 | 1.009 [0.962, 1.058] | 1.060 | 0.808 |
| Words | 4,096 | ¼ | 0.997 [0.979, 1.052] | 1.266 | 0.906 |
| Words | 4,096 | ½ | 0.994 [0.947, 1.008] | 1.171 | 0.858 |
| Words | 4,096 | ¾ | 1.030 [0.966, 1.063] | 1.249 | 0.803 |
| Words | 65,536 | 0 | 1.004 [0.986, 1.044] | 1.112 | 1.049 |
| Words | 65,536 | ¼ | 0.994 [0.956, 1.037] | 1.337 | 0.956 |
| Words | 65,536 | ½ | 0.998 [0.978, 1.024] | 1.164 | 1.027 |
| Words | 65,536 | ¾ | 1.000 [0.982, 1.019] | 1.194 | 1.035 |

Every 65,536-element Vive/previous interquartile range includes parity. The Rust and C++ ratios still include differences in container layout and allocation.

The launch ledger records the actual working directory, argument vector, PID, and exit time for 2,287 child processes. All exited successfully. The driver recorded compiler selections and exited successfully.

[Timing rows](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/deque-gap/results/checked/timings.tsv) · [Allocation audits](results/checked/allocations.tsv) · [Environment](results/checked/environment.json) · [Compressed launch ledger](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/deque-gap/results/checked/dispatch.jsonl.gz)

The original driver checked the sum of allocation calls against frees, then wrote the free count in both total columns. A separate replay of the 72 retained audit binaries reproduced every total and digest. The replay records malloc, calloc, and first allocations through realloc separately. [Allocator call replay](results/checked/allocator-calls.tsv)

## Rejected C helper relocation

`9cb3d395` removed `vv_slots_reserve_gap` from the runtime header but moved its algorithm into a compiler C template. This was incorrectly presented as native-Vive progress and was rejected. The existing checked-procedure matcher emits the same reserve, payload movement and occupancy updates directly. The Vive library, matcher and source operations are unchanged. Allocation and the C backend remain trusted.

Compared with `00f9b021`, Apple Clang 21 generated identical application `__TEXT,__text` sections for wrapped words, wrapped two-word owners and repeated-growth records at both `-O2` and `-O3`. This is a comparison of six object sections, not a new timing run or equality of complete binaries. [Object results](results/helper-removal/objects.json)

An independent Linux comparison found identical `.text` and instruction/relocation records for Clang 18 at both levels and GCC 13 at `-O2`. GCC `-O3` changed register/instruction layout in two clients; this evidence does not establish equal performance there. [Linux object results](results/helper-removal/linux-objects.json)

The candidate passed 40,356 sparse, 4,080 wrapped-resource and 48 early-stop histories under ASan/UBSan, plus 150 reference cases and two loan/disposal rejections. The early-stop source deliberately differs from the recognized procedure and retains its original partial effects. The paired conformance and borrowed-key checks were also rerun. These finite checks do not prove general native refinement or Rust performance parity.
