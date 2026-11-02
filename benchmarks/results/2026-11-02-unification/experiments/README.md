# Controlled native experiments

Each cell gives **stock post-unification time divided by variant time**, expressed as the range of the two cohort medians. Values above one favor the variant. The ratios use paired samples with the same inputs. Each run also times the unmodified before, after, C++ and Rust arms and a second binding of the exact after library named `same-code`. The raw files retain order-statistic intervals for each stock/variant comparison.

Each cohort runs four complete rotations of all its arms with a 4 ms calibration target and seeds 143063 or 990517. Changes to bounds checks or data layout can also change Clang's unrolling, branching and instruction placement. A measured effect belongs to the whole tested change. [Replay command](../README.md#scope-and-reproduction) · [Exact patches](../variants/) · [Case and arm definitions](../groups.json)

## Owned-buffer compaction

The checked procedure allocates and copies the caller's buffer, collapses runs, computes the reverse digest and frees the private copy. The original scan has a guarded clone. The current scan retains a check before each next-word load. Restoring the versioned region in the optimizer probe makes the load at PC13 provably safe. The native diagnostic emits the clone with the original checked fallback. `calloc-copy` changes only the allocation primitive before the required full copy. [Checked-plan probe](../probes/CompactionPlan.lean) · [Selected trace](../probes/compaction-plan.txt)

| Change | M5 mixed | M5 long | Xeon mixed | Xeon long |
|---|---:|---:|---:|---:|
| Guard at scan entry, checked fallback | 1.38× | 2.21× | 0.92–0.93× | 1.18–1.21× |
| Use calloc before the full copy | 0.80–0.81× | 0.75–0.76× | 0.94–0.95× | 0.97–0.98× |
| Guarded scan and calloc | 1.03–1.06× | 1.22–1.28× | 0.89× | 1.19–1.21× |
| Original compiler, always take its checked scan | 0.79–0.80× | 0.71–0.76× | 0.72× | 0.79–0.80× |
| Reject an oversized header before the scan | 1.38–1.39× | 2.09–2.23× | 1.14–1.15× | 1.87–1.88× |
| Original worker behind the current wrapper | 1.35–1.36× | 2.15–2.23× | 0.92× | 1.19–1.21× |
| Place the guarded clone after the ordinary blocks | 1.37–1.40× | 2.15–2.24× | 0.92× | 1.19–1.21× |
| Carry the loaded word across the equality branch | 1.36–1.37× | 2.16–2.21× | 1.16× | 1.90–1.92× |

[M5 A](m5-compact-a.json) · [M5 B](m5-compact-b.json) · [Xeon A](xeon-compact-a.json) · [Xeon B](xeon-compact-b.json) · [M5 A](m5-compact-layout-a.json) · [M5 B](m5-compact-layout-b.json) · [Xeon A](xeon-compact-layout-a.json) · [Xeon B](xeon-compact-layout-b.json)

Bypassing the original guarded loop makes Xeon long runs 2.17× slower than original Vive. Restoring the guard in the current worker helps on both hosts, but its Xeon long-run time is still 1.46× the old compiler's. Moving the clone after the ordinary blocks, or using the genuine original worker inside the current wrapper, produces identical Xeon instructions to the guarded variant. Switching only malloc to calloc cannot account for that residual.

The two guarded Xeon loops both unroll eight scalar words. In the frequent all-duplicate case the original falls through to the next load. The restored clone takes seven additional unconditional jumps per eight words. Carrying the just-loaded word through the equality branch removes those jumps and eight register copies. It took 0.91–0.92× pre-unification time on Xeon long runs and 0.96–0.97× on mixed runs. M5 reached 0.52–0.58× and 0.76× respectively. Those timings measure the combined change to jumps and register copies. The early-count variant also recovers the long-run gap using the private-copy ABI's malformed-count behavior.

The original and current compaction exports and all eight compaction variants each passed the 64 historical calls covering null inputs, malformed counts, allocation denial, result sentinels and unchanged caller storage on each host. The normal driver also checks full digests and caller inputs for both timed shapes. [Historical refusal oracle](../../../../core/bench/optimizer/holdout/check.py)

## PNG scanlines

| Up change | M5 stock/variant | Xeon stock/variant |
|---|---:|---:|
| Elide the two already-fitted fixed-width guards | 2.19× | 2.71–2.72× |
| Fuse inputs, keep the packed-word arithmetic | 1.23–1.24× | 1.06–1.08× |
| Use a checked byte-add loop, keep the initial copy | 2.31–2.32× | 3.27–3.29× |
| Fuse inputs in the checked byte-add loop | 2.80× | 3.99–4.01× |

| Paeth change | M5 stock/variant | Xeon stock/variant |
|---|---:|---:|
| Elide the fitted per-pixel guards | 0.99× | 0.98–1.01× |
| Read both source rows directly, keep scalar packed arithmetic | 1.01× | 0.98–1.03× |
| Read both sources directly, use four 16-bit predictor lanes | 1.15× | 1.21–1.23× |

Up's eight-byte packed loop retains an interior bounds branch. On M5 the fused byte source instead emits four NEON byte adds per 64 bytes, as both controls do. The fused implementation came within about 1% of each M5 control's median time. The Paeth copy and guard experiments alone yield little consistent improvement. Its lane experiment computes four independent channel predictors together. It keeps the checked public wrapper and the general fallback for other row shapes. [Vive source variant](../probes/png-one-pass-byte.vive.patch)

[M5 A](m5-png-up-a.json) · [M5 B](m5-png-up-b.json) · [Xeon A](xeon-png-up-a.json) · [Xeon B](xeon-png-up-b.json) · [M5 A](m5-png-paeth-a.json) · [M5 B](m5-png-paeth-b.json) · [Xeon A](xeon-png-paeth-a.json) · [Xeon B](xeon-png-paeth-b.json)

## WavPack flags

| Change | M5 stock/variant | Xeon stock/variant |
|---|---:|---:|
| Use the saved checked one-bit reader from #33 | 1.25× | 1.33–1.34× |
| Keep the position and gaps in locals with the general reader | 1.10× | 1.01–1.02× |
| Use the one-bit reader and local cursor | 1.38× | 1.32–1.34× |
| Use the independent C++ body with the generated ABI admission | 1.42–1.43× | 1.05–1.06× |

The general literal-width reader still splits into a wide load and a near-end path. In M5 code, 1,150 of the 1,216 replayed flag reads take the wide path. The checked one-byte reader removes that split, and Clang unrolls all 16 reads. Localizing the batch cursor additionally helps on M5. With both changes, M5 Vive took 1.025–1.032× the time of the C++ body with matched ABI checks. Xeon's one-bit variant alone beat the stock C++ control. The trace includes cursor jumps between one-bit calls and does not time complete residual reconstruction. [Captured positions and acceptance history](../../../cases/wavpack/README.md)

[M5 A](m5-bits-a.json) · [M5 B](m5-bits-b.json) · [Xeon A](xeon-bits-a.json) · [Xeon B](xeon-bits-b.json)

## Borrowed DocIDs

| Change | M5 early | M5 equal | M5 late | Xeon early | Xeon equal | Xeon late |
|---|---:|---:|---:|---:|---:|---:|
| Call libc for the common nonempty prefix | 0.71–0.73× | 0.93× | 0.99–1.01× | 0.76–0.77× | 1.30–1.36× | 1.22–1.24× |
| Compare the first eight bytes inline, call libc for the remainder | 1.13–1.16× | 0.91–0.94× | 0.96–0.98× | 1.13–1.14× | 1.38–1.43× | 1.29–1.31× |

The public export, its admission and output writes remain the same. The early corpus uses actual ID differences within the first eight bytes. Equal and final-byte mismatches are controlled longer scans. M5's libc and the Xeon's selected glibc routine use different vector paths. The Xeon result favors combining the existing early exit with libc on the remainder. M5 retains a measurable cost on equal inputs with that combination. These variants matched an independent lexicographic oracle across 8,440 prefix, mismatch, alignment and alias cases. Pass the rebuilt native library paths to [the byte-order oracle](../probes/check_order.py) to repeat the check. [Case history](../../../cases/key_compare/README.md)

[M5 A](m5-docid-a.json) · [M5 B](m5-docid-b.json) · [Xeon A](xeon-docid-a.json) · [Xeon B](xeon-docid-b.json) · [M5 A](m5-docid-prefix-a.json) · [M5 B](m5-docid-prefix-b.json) · [Xeon A](xeon-docid-prefix-a.json) · [Xeon B](xeon-docid-prefix-b.json)

## Borrowed policy frames

| Case | M5 endpoint checks | M5 exact frame | Xeon endpoint checks | Xeon exact frame |
|---|---:|---:|---:|---:|
| `defradb-limit-single` | 1.03–1.04× | 1.27–1.37× | 1.27–1.29× | 1.40–1.41× |
| `defradb-limit-offset` | 0.93–1.03× | 1.23–1.24× | 1.20–1.21× | 1.34–1.36× |
| `defradb-cursor-single` | 0.93× | 1.12–1.15× | 1.03–1.08× | 1.04–1.06× |
| `defradb-cursor-page` | 0.98–0.99× | 1.15–1.16× | 1.09–1.11× | 1.05–1.12× |

The first change uses inclusive endpoints for disjointness and overflow checks. The second specializes admission for the observed four- or five-word count and uses the general checked path for other lengths. Both keep the original action body. On M5 the exact frame reaches the first policy load at function offset 0x38, down from 0x68 for limit and 0x60 for cursor. In addition to the full workload checks, each variant matched independent range arithmetic on 462,827 address/count/output triples and all actions on 7,500 live frames. Run [the admission oracle](../probes/check_admission.py) with `--built /tmp/vive-a --variants /tmp/vive-variants` after replaying the limit and cursor experiments. The remaining Xeon cursor-page gap merits separate inspection of the native checks and code placement. [Limit histories](../../../cases/defradb_limit/README.md) · [Cursor histories](../../../cases/defradb_cursor/README.md)

[M5 A](m5-limit-a.json) · [M5 B](m5-limit-b.json) · [Xeon A](xeon-limit-a.json) · [Xeon B](xeon-limit-b.json) · [M5 A](m5-cursor-a.json) · [M5 B](m5-cursor-b.json) · [Xeon A](xeon-cursor-a.json) · [Xeon B](xeon-cursor-b.json)
