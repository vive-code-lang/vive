# Disposing recursive owning slots on a bounded native stack

The three frozen programs construct an automatic recursive slot chain, traverse the same chain with an explicit loop, and combine nested slots, a buffer and compaction. Each runs on a pthread with a 128 KiB stack. The mixed program also replays the 12-branch ordered trace captured before the disposer change. All qualifying issuers match all 25,638 marker and free records in that trace.

| Clang `-O2` compiled text | Automatic chain | Manual chain | Mixed disposal |
|---|---:|---:|---:|
| Original `61fe950a3` | 288 B | 452 B | 430 B |
| Fixed `d9cffebdd` | 590 B | 943 B | 791 B |
| Pre `b5df8260c` | 590 B | 943 B | 791 B |
| Post `c6014b6e7` | 590 B | 943 B | 791 B |

The original automatic chain received `SIGSEGV` at depth 8,192. The manual original chain completed all 262,144 acquisitions and releases. The original mixed chain received `SIGSEGV` at depth 262,144. The fixed, pre and post issuers completed both simple chains and the mixed run on the same stack. Each mixed run acquired and released 524,289 allocations and preserved 262,145 ordered data markers. Both Clang and GCC produced these outcomes.

The fix increased mixed read-only data from 16 to 44 bytes in the Clang `-O2` unit. The report also records emitted C, object and section bytes and compiler-reported static stack under `-O2` and `-Os`. These are stack, allocation, destruction-order and code-size observations. The six native activation-frame cases separately time live buffers retained across recursive calls. [Activation frame timings](core-activation-frames.md)

Use `./benchmarks/bench study core-recursive-disposal -- --full --profile both --help` for the complete recipe and `--check-only` for the short stack and ordered-trace checks. [Raw comparisons](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/research/core-recursive-disposal.json.gz)
