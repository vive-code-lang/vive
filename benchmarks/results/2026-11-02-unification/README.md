# Native Core performance across unification

Two of the 13 cases slowed down in both cohorts on both CPUs. They exercise the same owned-buffer compaction loop. With long runs of duplicate words, post-unification Vive took 17–29% more time on Apple M5 Max and 72–75% more on Intel Xeon Platinum 8573C. PNG Up improved by about 2–3% on M5 and 7% on Xeon. Five other kernels produced identical before/after object instructions on each host.

## Results

Each entry pools 48 observations from two independent 24-block cohorts on the same host. Time is the median elapsed nanoseconds per unit. Ratios are medians of paired observations within a block. A ratio above one means post-unification Vive took longer. Each raw report retains the per-cohort 95% interval, seeds, order, checksums and call counts.

| Case | Unit | M5 pre → post (ns/unit) | Post/pre | Post/C++ | Post/Rust | Xeon pre → post (ns/unit) | Post/pre | Post/C++ | Post/Rust |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `compact-mixed` | payload word | 0.718 → 0.786 | 1.06× | 0.83× | 0.82× | 0.849 → 0.952 | 1.12× | 0.55× | 1.05× |
| `compact-long` | payload word | 0.410 → 0.528 | 1.27× | 0.82× | 0.80× | 0.418 → 0.723 | 1.74× | 1.01× | 1.53× |
| `png-up` | byte | 0.080 → 0.078 | 0.98× | 2.83× | 2.83× | 0.126 → 0.120 | 0.93× | 3.99× | 3.97× |
| `png-paeth` | byte | 1.118 → 1.115 | 1.00× | 1.15× | 1.15× | 1.661 → 1.682 | 1.01× | 1.21× | 1.37× |
| `wavpack-sign` | bit read | 0.979 → 0.982 | 1.00× | 1.53× | 1.53× | 1.553 → 1.574 | 1.00× | 1.11× | 1.41× |
| `ivf-packet` | packet header | 1.444 → 1.428 | 0.99× | 0.94× | 0.95× | 3.031 → 3.095 | 1.01× | 0.90× | 0.99× |
| `defradb-docid-early` | DocID comparison | 1.937 → 1.988 | 1.01× | 0.78× | 0.81× | 4.160 → 4.083 | 1.01× | 0.66× | 0.92× |
| `defradb-docid-equal` | DocID comparison | 2.788 → 2.850 | 1.00× | 0.99× | 1.06× | 7.558 → 7.351 | 1.00× | 1.26× | 1.43× |
| `defradb-docid-late` | DocID comparison | 3.030 → 3.102 | 1.00× | 1.02× | 1.06× | 7.225 → 7.129 | 1.01× | 1.07× | 1.36× |
| `defradb-limit-single` | policy decision | 1.638 → 1.690 | 1.03× | 1.11× | 1.10× | 4.016 → 4.136 | 1.02× | 1.14× | 1.40× |
| `defradb-limit-offset` | policy decision | 1.632 → 1.528 | 1.00× | 1.07× | 1.09× | 3.524 → 3.602 | 1.00× | 1.10× | 1.21× |
| `defradb-cursor-single` | policy decision | 1.539 → 1.553 | 1.01× | 0.97× | 1.00× | 3.630 → 3.814 | 1.00× | 1.08× | 1.23× |
| `defradb-cursor-page` | policy decision | 1.499 → 1.489 | 1.00× | 0.99× | 1.00× | 3.725 → 3.729 | 1.00× | 1.22× | 1.32× |

[M5 cohort A](measurements/m5-a.json) · [M5 cohort B](measurements/m5-b.json) · [Xeon cohort A](measurements/xeon-a.json) · [Xeon cohort B](measurements/xeon-b.json)

## What explains the gaps

- **Compaction.** The old compiler guarded the scan once and entered an unchecked copy of the loop. In the unified optimizer, proving the store at PC16 safe redirects its refusal edge to the success destination. The downstream cursor analysis still treats a refused store as changing the owner. At the merge it loses `n < data.length`, so it cannot prove the next load safe. Restoring just the original refusal destination, or preserving state on store refusal, recovers the proof for PC13. The Lean probe also proves that refusal preserves the modeled state. On Xeon the guard alone leaves seven extra jumps per eight duplicate words. Carrying the loaded word through the equality branch removes those jumps and restores the pre-unification performance on both hosts. [Executed optimizer probe](probes/CompactionPlan.lean) · [Native experiments](experiments/README.md#owned-buffer-compaction)
- **PNG Up.** Vive copies the residual row into the destination and then adds eight packed bytes at a time. Rewriting the same checked Core source as one byte-add loop over both inputs lets Clang generate wide vector adds. This made the 2,048-byte row 2.8× faster on M5 and 4.0× faster on Xeon. It reached the C++ and Rust control times. [Source change](probes/png-one-pass-byte.vive.patch) · [Measured variants](experiments/README.md#png-scanlines)
- **PNG Paeth.** The four RGBA channels can compute their predictor distances in parallel. Replacing the packed scalar arithmetic with four signed 16-bit SIMD lanes closed the M5 control gap and reached the Xeon C++ control. Xeon Rust remained faster. Removing the preliminary copy alone had little effect. The SIMD variant is a native lowering experiment. [Measured variants](experiments/README.md#png-scanlines)
- **WavPack flags.** Both Vive revisions fold the literal width to one, but the general reader still chooses between a wide load and a near-end byte load. The checked one-bit reader from issue #33 uses one byte and lets Clang unroll this batch. It cut time per flag by 20% on M5 and 25–26% on Xeon. Keeping the cursor and gaps local recovered another 9% on M5. The corresponding decoder issue tracks full-program CPU and PCM equivalence. [Primitive experiment](experiments/README.md#wavpack-flags) · [One-bit reader](https://github.com/vive-code-lang/vive/issues/33) · [Hybrid decode qualification](https://github.com/vive-code-lang/vive/issues/35)
- **DefraDB DocIDs.** Vive's eight-byte comparisons exit quickly for real IDs that differ near the start. Equal and final-byte-difference controls exercise the full 40 bytes. Xeon's libc comparison helps those two cases but hurts the early exit. Comparing the first eight bytes inline before calling libc improved all three Xeon shapes. M5's original scan still led on equal inputs. [Borrowed comparison experiments](experiments/README.md#borrowed-docids)
- **DefraDB limit and cursor decisions.** These small calls repeatedly validate borrowed word frames. Specializing admission for the actual four- or five-word frame, with the general checked path for other lengths, sped up Xeon's limit-single by 1.40–1.41×. The cursor-page gain was smaller. Equivalent endpoint tests also changed the Xeon result, so the remaining gap depends on the generated native checks and code layout. [Admission experiments](experiments/README.md#borrowed-policy-frames)

On M5, the IVF packet-header export has the same 32-bit and unaligned 64-bit field loads on all four arms. Both Vive revisions produced identical object instructions. Its timings cluster around Rust and are faster than the C++ control on both hosts. The corpus covers the fixed header and leaves packet allocation, payload handling and I/O to the port. [IVF input history](../../cases/ivf/README.md)

### GitHub handoff

| Workstream | Open issues |
|---|---|
| Compaction | [#81 Preserve the bounds proof](https://github.com/vive-code-lang/vive/issues/81) · [#82 Recover Xeon loop throughput](https://github.com/vive-code-lang/vive/issues/82) |
| PNG | [#83 Fuse the Up pass](https://github.com/vive-code-lang/vive/issues/83) · [#84 Use four predictor lanes for Paeth](https://github.com/vive-code-lang/vive/issues/84) |
| DefraDB | [#85 Reduce policy-frame admission cost](https://github.com/vive-code-lang/vive/issues/85) · [#86 Accelerate full-length DocID comparisons on Xeon](https://github.com/vive-code-lang/vive/issues/86) |
| WavPack | [#33 One-bit reader evidence](https://github.com/vive-code-lang/vive/issues/33#issuecomment-6571348989) · [#35 Full-decoder follow-up](https://github.com/vive-code-lang/vive/issues/35#issuecomment-6571349342) |

## Scope and reproduction

The before compiler is the parent of the first shared checked-IR commit. The after compiler is the published whole-tree unification audit. The workload sources were held fixed at `6e92cd451`. Every arm used its own native toolchain and the same corpus, driver and clock on a given host. Vive C and the independent C++ controls used the same Clang optimization and CPU flags. [Before](https://github.com/vive-code-lang/vive/commit/b5df8260c36f9208b1617c1a51c9fc84aace0bed) · [First shared IR](https://github.com/vive-code-lang/vive/commit/61e25c504) · [After](https://github.com/vive-code-lang/vive/commit/36e7c6ace874c240f31e1272ac0de68084c01165) · [Case sources and historical evidence](https://github.com/vive-code-lang/vive/tree/6e92cd45124011e862b62a848b76a017cd55b48d/benchmarks/cases)

| Host | Native tools | Scheduling | Build, check and sample | Reuse binaries, check and sample |
|---|---|---|---:|---:|
| Apple M5 Max, arm64 macOS | Apple Clang 21.0.0, rustc 1.96.0 | OS scheduler | 31.2 s | 18.9 s |
| Intel Xeon Platinum 8573C, x86-64 Linux | Clang 18.1.3, rustc 1.88.0 | Samples pinned to CPU 84 | 13.1 s | 10.6 s |

The wall times cover the full 13-case run from prepared C. They exclude rebuilding Lean and generating that C. The Xeon's SMT sibling was 0.00% and 0.19% busy across the respective stock cohorts, with no cgroup CPU throttling. The two hosts also differ in OS, compiler version and libc.

The four stock cohorts produced 4,992 timed arm samples. Each block gave all four implementations the same seed and call count. The driver checked complete outputs and refusal behavior outside the clock, then checked the timed result witnesses for agreement across arms. Each case README describes its larger execution and the costs that remain outside its timer. The measured units are payload words, scanline bytes, flag reads, packet headers, DocID comparisons and individual policy decisions. Full codec and database timings have their own fixtures.

From a checkout containing this study, prepare the original inputs once and reuse them across hosts. The module guide describes toolchain selection and single-case runs. [Runner guide](../../README.md)

```sh
git worktree add --detach ../worktrees/vive-bench-inputs 6e92cd451
git worktree add --detach ../worktrees/vive-bench-pre b5df8260c
git worktree add --detach ../worktrees/vive-bench-post 36e7c6ace
../worktrees/vive-bench-inputs/benchmarks/bench prepare \
    --before ../worktrees/vive-bench-pre --after ../worktrees/vive-bench-post --out /tmp/vive-inputs
./benchmarks/bench run --prepared /tmp/vive-inputs --out /tmp/vive-a \
    --blocks 24 --sample-ms 5 --seed 20261102
./benchmarks/bench run --built /tmp/vive-a --out /tmp/vive-b \
    --blocks 24 --sample-ms 5 --seed 917431
./benchmarks/bench diagnose compact-long --out /tmp/vive-a
python3 benchmarks/results/2026-11-02-unification/replay.py \
    --built /tmp/vive-a --out /tmp/vive-variants
```

On Linux, pass `--cpu` with a suitable logical CPU to both timing commands and the replay. The replay accepts experiment names such as `compact` or `png-up`, and `--check-only` compiles and checks those variants without timing them. It applies the recorded source patches to the original emitted C or C++ control, rebuilds with the original flags and links the matching runtime. [Experiment definitions](groups.json) · [Diagnostic source patches](variants/)
