# Collect reachable instructions in source order

The historical Core checker walked a procedure's graph and marked visited instructions in a bitmap. Its final step converted the entire instruction array to a numbered list and filtered out unvisited entries. The candidate walked the bitmap backwards and prepended only the visited instructions. Both produced the same source-ordered instruction/program-counter pairs and the same diagnostics. The candidate was a retired compiler experiment. [Original Core source](https://github.com/vive-code-lang/vive/blob/265c35f80271a254032b919c6938fc6677d4a5f7/core/Vive/Values/Instantiation.lean) · [Candidate source delta](collector.patch)

```sh
./benchmarks/bench study core-reachable-collector
./benchmarks/bench study core-reachable-collector -- --profile original --output /tmp/reachable.json
./benchmarks/bench study core-reachable-collector -- --history-only
./benchmarks/bench study core-reachable-collector-instructions
./benchmarks/bench study core-reachable-collector-instructions -- --full --artifacts /tmp/reachable-ir
```

## Whole compiler commands

The quick profile runs CAVLC C export and two B-tree reference operations with eight and 32 elements. It compares independently built stock and candidate tools over two rotated blocks. The full profile uses the original 28 commands, including fifteen FFmpeg exports, typed checks, reference runs, a low-level export, and both no-argument startup errors. Each case uses all 24 permutations of four linked compiler images. The 2,688 children keep the original case and arm order.

The four arms distinguish source changes from build variation. A and N are the stock source at `265c35f8`, respectively built with an incremental cache and from an empty one. S and T apply the six-line collector change at `2c1bdb7b` to the same source and use the corresponding incremental and empty-cache builds. The public source recipe builds a stock seed at `010295b8` for the incremental arms. The original four builds started with 2,257, zero, 2,257 and zero Lake files. Complete program output, diagnostics, status and exported Clang objects are compared before each timing window. Source-equivalent image pairs must have identical bytes and distinct physical files.

The clock starts before launching the complete compiler and stops after the child exits. Linux additionally reads the live executable identity, affinity and processor. `--cpu N` pins a physical lane and records sibling busy ticks. `--idle-seconds 5.345` records the idle window used by the original operator. `--case` selects a named original command, `--blocks` chooses its balanced-block count, and `--artifacts DIR` retains complete outputs and Clang objects. The first source build needs Lean 4.19.0 and Clang. `--lake`, `--jobs` and `--threads` select the compiler and build parallelism.

For every block, the release estimate is the mean of the two candidate log times minus the mean of the two stock log times, averaged equally across the group's commands. The original 95% interval resamples the 24 statistical blocks 6,000 times. The same-source contrasts compare the two stock and the two candidate images separately. All 43 original group estimates and both controls recompute from the retained samples. [Original observations](original-samples.json.gz) · [Original effects and intervals](original-effects.json) · [Cases and source roles](study.json)

The original 47.32-second run measured **+0.01% [−0.69%, +0.86%]** on its prespecified CAVLC and B-tree group. The table gives the source effect on total compiler-process time in each full run. A negative value means a shorter runtime.

| Complete compiler workload | Original trial | Restored executables | Rebuilt executables |
| --- | ---: | ---: | ---: |
| CAVLC and both B-tree references | +0.01% [−0.69%, +0.86%] | −0.72% [−0.88%, −0.56%] | −0.70% [−0.97%, −0.39%] |
| Three typed frontend checks | +1.51% [+0.80%, +2.18%] | +1.55% [+1.25%, +1.79%] | +1.72% [+1.54%, +1.90%] |

The two fresh full runs used separate 2,688-process windows on a Xeon 8573C and took 39.84 and 39.78 seconds. The 12-child quick profile took about 0.24 seconds on a warm compiler cache. All eight elapsed-test executables and both earlier instruction-test executables matched their archived originals byte-for-byte. The full comparisons also reproduced all 176 retained compiler outputs and object witnesses. [Qualification](qualification.json) · [Fresh samples and diagnostics](observations.json.gz)

The original sensitivity analysis removes an entire four-arm case/block when any child observes a busy hardware sibling. On the primary group it gave −0.20% [−0.73%, +0.39%] for the original trial and −0.72% and −0.70% in the two fresh runs. The following commands recompute all program medians and the 4,000-resample sensitivity on either the original tape or a fresh window.

```sh
study=benchmarks/studies/core/reachable_collector
python3 benchmarks/studies/core/compiler_trials/inspect_samples.py "$study/study.json" "$study/original-samples.json.gz"
python3 benchmarks/studies/core/compiler_trials/inspect_samples.py "$study/study.json" "$study/observations.json.gz" --window rebuilt_from_source_full
```

The historical collector was retired after its primary interval included zero and typed checks took longer. A later integration had a separate correctness evaluation. The elapsed measurements use the two compiler revisions in this study.

## Guest instruction counts

The earlier instruction screen used the stock compiler at `010295b8` and the candidate at `25d20a30`. The default counts the complete CAVLC export under Callgrind. The full selector also exercises MP3, Matroska, G.711, FLAC, the owned-record reference and both B-tree references. It retains every complete result, whole-process guest instructions, and the calls and inclusive instructions for the observed list and collector functions. The visible incoming `reachable` symbol measures only the calls that survive native compiler inlining.

A separate straight-line procedure contains 4,096 instructions. This case uses the later `265c35f8` and `2c1bdb7b` sources and emits 194,697 bytes of C. Its original whole-process counts were 570,035,979 and 562,992,774 guest instructions. Callgrind duration reports the cost of collecting diagnostics. The elapsed compiler comparison above uses ordinary native processes. [Original instruction observations](instruction-cases.json)

The two fresh complete instruction screens took 71.70 and 71.75 seconds. The bounded CAVLC pair took about five seconds. All 18 captured compiler outputs matched the original bytes. Each of the 16 earlier profiles reproduced the named function call counts. Three of the 16 reproduced every named inclusive instruction total exactly. The raw report retains both the call counts and the inclusive totals for each case.

## Compiler module size

`./benchmarks/bench study core-reachable-collector-footprints` measures the actual Lean-generated `Instantiation.c` and its ELF object on Linux. Stock and collector C were 77,018 and 76,324 bytes. Their complete objects were 62,368 and 61,424 bytes. GNU `size` reported 33,269 and 32,621 text bytes, a reduction of 648. The ELF executable `.text` sections measured 30,399 and 29,727 bytes, a reduction of 672. Both fresh and original products gave those extents.
