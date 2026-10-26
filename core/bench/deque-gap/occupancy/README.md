# Deque occupancy costs

For the 65,536-word checked deque, making every occupancy read succeed on an in-bounds index while forcing the original flag stores took 1.009–1.035× the time of the ordinary checked program across four heads. Removing the flag stores as well made the same-layout diagnostic faster. These results motivated testing a storage representation that can avoid those stores while preserving which cells are occupied.

Each workload constructs and rotates a full ring, grows it once, then drains it from alternate ends. All Vive arms use the same generated source at `36494b0`. Its C source matches the earlier shorter-segment release. The five headers change native storage support for this one diagnostic. The unchecked arms would accept invalid operations on other inputs. The Rust arm uses the original matched `VecDeque` client. [Workload and original release](../shorter-ring/README.md) · [Generated C and exact headers](sources/)

| Arm | Occupancy reads | Flag writes | Storage allocated |
|---|---|---|---|
| checked | Ordinary | Ordinary | Payload and flags |
| checked_store | Ordinary | Forced with volatile | Payload and flags |
| bounds_store | Numeric bounds only | Forced with volatile | Payload and flags |
| bounds | Numeric bounds only | None | Payload and flags |
| payload | Numeric bounds only | None | Payload only |

Two four-arm groups share the Rust and `bounds_store` controls. Each cell contains all 24 orders. The table gives median elapsed-time ratios within a block for the longest run. A value below one favors the numerator. [Paired quartiles](qualified/ratios.tsv)

| Ratio | Head 0 | Quarter | Half | Three quarters |
|---|---:|---:|---:|---:|
| checked / Rust | 0.928 | 1.108 | 1.262 | 1.183 |
| checked_store / checked | 1.306 | 1.211 | 1.153 | 1.174 |
| bounds_store / checked_store | 0.791 | 0.826 | 0.880 | 0.874 |
| bounds_store / checked | 1.035 | 1.009 | 1.025 | 1.022 |
| bounds / bounds_store | 0.850 | 0.739 | 0.661 | 0.704 |
| payload / bounds | 1.157 | 1.157 | 1.136 | 1.105 |
| payload / Rust | 0.939 | 0.958 | 0.985 | 0.945 |

Forcing stores changes the cost of the checked control. Comparing only against that control overstates the case for eliminating reads. Removing the flag allocation after suppressing stores slowed all four heads in the long run. The quartiles of each payload/bounds ratio exceed one. The measurements do not isolate allocator placement, cache behavior or an individual instruction.

The three cohorts ran on CPU 30 of a Xeon Platinum 8573C with Clang 18.1.3 and Rust 1.88. Each TSV retains every timed sample. Each dispatch ledger retains the original child output, exit status, PID and command, including warmups.

| Cohort | Elements | Timed rows | Interval range | Samples below threshold |
|---|---|---:|---:|---:|
| [Four lifecycles](short/) | 4,096 and 65,536 | 1,536 | 45.4 µs–4.03 ms | 519 below 100 µs |
| [First long run](steady-state/) | 65,536 | 768 | 49.80–237.68 ms | 368 below 100 ms |
| [Recalibrated long run](qualified/) | 65,536 | 768 | 117.28–254.65 ms | 0 below 100 ms |

The first long run sized each head from a short-run median. The final run used 130 ms divided by the fastest observed per-lifecycle interval at that head in the first long run, then used that repeat count for every arm. At head zero, checked/Rust moved from 1.093× in the short cohort to 0.947× and 0.928× in the long cohorts. At half head it moved from 1.221× to 1.245× and 1.262×. Short-run layout removal looked close to neutral, unlike both long runs.

The release and GCC sanitizer builds reproduced all 520 small-to-large word digests used to qualify the diagnostic. The saved build and timing scripts preserve their original host paths. On another host, map the archive path to a built checkout of `36494b0` and the clock-object path to the corresponding `wrap_words` output of the shorter-ring harness. Each long driver imports the source directory's `build.py`. [Original compiler and check outputs](sources/build.jsonl.gz)
