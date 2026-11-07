# Native text timings across link placements

In the mixed UTF-8 range request, the checked Vive and Rust workers each had the lower paired median at eight of sixteen link placements in both schedules. The complete request validated 65,536 borrowed bytes and made 4,096 queries. Every call returned the original independent result. The linker reused the same compiled worker for each language at every placement. [Issue #136](https://github.com/vive-code-lang/vive/issues/136) · [Pinned fixture and clock](https://github.com/vive-code-lang/vive/tree/edb7ba25ad083c281197c93f2195f6e5fb1141d0/benchmarks/studies/stdlib/utf8_borrowed_ranges)

| Mixed request on Xeon 8573C | Original stock evidence | Fresh seed 143063 | Fresh seed 7112026 |
| --- | ---: | ---: | ---: |
| Vive / Rust elapsed, original unpadded link | 0.768 | 0.759 | 0.752 |
| Vive / Rust elapsed, original 32-byte padding | 1.108 | 1.109 | 1.102 |
| Range of paired median ratios across sixteen placements | — | 0.741–1.109 | 0.734–1.105 |
| Vive elapsed across placements, µs/request | — | 51.6–58.7 | 51.6–59.1 |
| Rust elapsed across placements, µs/request | — | 50.7–70.2 | 50.8–70.6 |

Clang 18.1.3 and Rust 1.88.0 each compiled their worker once at x86-64-v3. Padding advanced both the exported function and its query loop by exactly 0, 16, …, 240 bytes in the linked binaries. The original two links reproduced the recorded addresses modulo 64. Each fresh seed admitted eight pairs per placement on CPU 12 with its sibling idle. Two additional pairs missed the original scheduler criteria and remain in the raw data. Each child timed 2,262 complete requests. A separate Callgrind replay counted exactly 810,536 instructions for Vive and 979,213 for Rust at every placement. The change in elapsed time follows the link placement. The underlying hardware mechanism remains unmeasured.

## The original bounds-check question

The retained pre/post-unification comparison timed the stock binaries twice on Xeon. Its independent placements paired the original, restored-guard and removed-guard workers. The table separates those archived numbers from the fresh mixed-request replay above. Ratios below one favor the later compiler. [Original data](https://github.com/vive-code-lang/vive/blob/fd9e23da22285f2b1691a2cd9a19d4009bd7b544/benchmarks/results/2026-11-02-history/evidence/triage/primitives.json.gz)

| Historical workload | Stock later / earlier, two seeds | Range across matched offsets |
| --- | ---: | ---: |
| ASCII forward indices | 1.668 / 1.707 | 0.684–1.508 |
| UTF-8 reserve that fits | 1.485 / 1.518 | 0.672–1.471 |
| Empty match on Unicode | 1.065 / 1.066 | 0.855–1.099 |
| Typed keys, ascending | 1.042 / 1.045 | 0.973–1.031 |
| Typed keys, reverse | 1.039 / 1.024 | 0.985–1.050 |
| Typed keys, permuted | 1.058 / 1.036 | 0.986–1.047 |

Restoring all three legal guards in the later compiler ranged from 0.660× to 1.468× the original later time for ASCII forward indices, and 0.655× to 1.484× for reserve that fits. Removing all three from the earlier compiler also changed sign. The key controls relocated identical objects. These results give no performance reason to undo bounds-check elimination. Keep the actual linked application as its own measurement when a product decision depends on it.

The fresh replay uses the historical borrowed issuer `26c81bf25`, range workload `97c0af5f5` and clock from `edb7ba25a`. Restore the actor, complete elapsed samples, addresses and instruction observations with `python3 scripts/artifacts.py restore stdlib-text-placement-replay --from release`. [Reproduction and raw samples](https://github.com/vive-code-lang/vive/releases/download/evidence-2026-11-05/stdlib-text-placement-replay-20261106.tar.gz)
