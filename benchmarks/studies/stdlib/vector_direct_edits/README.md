# Ordered and swap edits of two-owner records

`stdlib-vector-direct-edits` replays the original three-arm complete vector lifecycle. Each repeat allocates 4,096 or 65,536 records. Each record contains two owned allocations and a scalar tag. The client performs up to 64 front or dispersed edits, folds every payload into a word and destroys the vector. The timer covers that entire repeated operation. Its output contains the accumulated digest and elapsed nanoseconds. [Original checked workload and independent Rust control](https://github.com/vive-code-lang/vive/tree/941042fba85e33f7236c38ab817157e5b30e6892/core/bench/vector-shifts) · [Original clock driver](https://github.com/vive-code-lang/vive/blob/941042fba85e33f7236c38ab817157e5b30e6892/core/bench/owned-vector/driver.c)

The preceding checked algorithm uses backward exchange for ordered removal. The direct checked experiment scans the prefix and suffix with the ordinary compaction cursor. Both share the same issuer, insertion operation, caller and record layout. The Rust opt2 control uses two boxed payloads per record. Both checked treatments also have their own original swap executable, even though both call swap removal. The four reissued C units matched the original exported bodies byte for byte. The matched build uses Clang `-O2 -std=c11 -DVIVE_OBSERVE=0` and Rust `-Copt-level=2 -Cpanic=abort`. [Direct checked procedure](remove.vive) · [Two-line workload selection](workload.patch)

The original M5 experiment ran eight cells with 24 matched blocks and three arms per block. It used 2,048 repeats at 4,096 records and 128 repeats at 65,536 records. All 576 positive intervals, completed digests, process outputs and original paired medians, inclusive quartiles and rank intervals reconciled. During part of the 65,536-record front-edit cell, a separate registered FFmpeg graph ran concurrently. The transpose study can replay the specific ordered-edit workload as a companion and records its overlap. The full vector study runs its own workload without starting FFmpeg. [Retained original timings](original-m5.tsv) · [Frozen schedule and independent digests](schedule.json) · [Registered transpose graph](../../ffmpeg/transpose_graph/README.md)

The fresh full schedule completed 576 timed children on each host, plus 24 admission calls. The Apple M5 Max ran the intact original programs in 235.01 seconds. The Xeon Platinum 8573C ran the source-built programs in 402.25 seconds. Its sibling CPU recorded 3,427 busy and 36,775 idle ticks during the full schedule. Both bounded Xeon seeds recorded zero busy ticks. For 4,096 and 65,536 front-ordered records, the paired direct/parent medians were 0.971 and 0.970 on M5, and 0.881 and 0.922 in the full Xeon schedule. The qualification includes all matched block intervals and the source comparison. [Two-host qualification](qualification.json)

The modern `vector-index-ordered` and `vector-index-swap` native cases measure the dispersed 4,096-record calls across two Core compilers, Clang++ and Rust. The separate `stdlib-allocation-vector-shifts` study counts allocations and frees. The three-arm study measures both edit modes at both record counts.

```sh
python3 benchmarks/studies/stdlib/vector_direct_edits/prepare.py
./benchmarks/bench study stdlib-vector-direct-edits
./benchmarks/bench study stdlib-vector-direct-edits -- --full --output /tmp/vector-edits.json
./benchmarks/bench study stdlib-vector-direct-edits -- --historical
```

Preparation requires Lean 4.19.0, Clang and Rust. It restores the public `941042fba` issuer and original workload, applies the retained direct-source edit and builds all six programs. The default runs all eight shapes with two matched blocks, 16 repeats at 4,096 records and two repeats at 65,536 records. It qualifies all 24 shape/arm digests with a separate one-repeat call before timing. `--full` restores the original blocks, repeat counts and ordering. `--historical` checks the archived 576 rows and computes their paired comparisons. `--cpu N` pins native children on Linux. To reuse prepared products, set `VIVE_VECTOR_DIRECT_EDITS` or pass `--products DIR`.

The direct procedure and numerical records come from the measured vector experiment. The original Vive source uses the repository’s Apache-2.0 WITH LLVM-exception license. [Repository license](../../../../LICENSE)
