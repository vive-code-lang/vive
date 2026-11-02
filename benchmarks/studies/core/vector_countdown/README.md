# Countdown compiler and vector-edit lifecycles

`core-vector-countdown-lifecycles` measures a compiler treatment on identical owning-vector source. The public parent is `941042fba`. The historical candidate adds three Lean modules and a small change to the native emitter. When its countdown plan admits an indexed buffer exchange, the emitter uses the exchange directly instead of repeating its index-versus-length comparison. The original parent and candidate have different ordered-edit machine text. Their swap machine text is identical on the original M5, which makes those four cells a control for run-to-run variation. [Emitter change](overlay/native.patch) · [Countdown analysis](overlay/CountdownBounds.lean)

The two checked compilers and the Rust opt2 control run the same complete two-owner vector lifecycles. Eight cells cross 4,096 and 65,536 records, front and dispersed edits, and ordered and swap removal. The original 24-block schedule used 2,048 or 128 repeats per process and produced 576 positive intervals. All original argv, complete digests, elapsed outputs and paired summary fields reconciled. The original candidate/parent medians range from 0.982 to 1.024 across the eight cells. The independent library experiment changes the removal source under a single compiler. The two experiments share the preceding checked and Rust programs and preserve separate timing tables. [Original compiler timings](original-m5.tsv) · [Vector source experiment and shared caller](../../stdlib/vector_direct_edits/README.md)

```sh
python3 benchmarks/studies/core/vector_countdown/prepare.py
./benchmarks/bench study core-vector-countdown-lifecycles
./benchmarks/bench study core-vector-countdown-lifecycles -- --full --output /tmp/countdown.json
./benchmarks/bench study core-vector-countdown-lifecycles -- --historical
```

The builder needs Lean 4.19.0, Clang and Rust. `--controls DIR` can reuse the preceding checked and Rust products from `stdlib-vector-direct-edits`. The default executes all eight real shapes in two bounded blocks. `--full` restores all 576 original intervals and repeat counts. `--historical` independently reconciles the retained table and computes its paired medians, inclusive quartiles and original seventh/eighteenth rank intervals. Use `VIVE_VECTOR_COUNTDOWN` or `--products DIR` for an alternate product directory.

Both M5 bounded seeds and both Xeon bounded seeds produced the original complete digests. Each checked 24 separate single-run digests and timed 48 children. The Xeon full schedule also checked 24 single runs and timed all 576 children in 392.20 seconds. Its eight candidate/parent paired medians ranged from 0.992 to 1.004. Sibling utilization was unobserved during the full schedule. Both bounded Xeon series recorded zero busy sibling ticks, with 83 and 84 idle ticks. The M5 full series is the original retained 576-child experiment. Both candidate C units reissued from the public compiler overlay matched their original files, including 10,811 bytes for ordered edits and 10,808 for swap edits. [Original and fresh qualification](qualification.json)

The retained compiler overlay and native workloads use the repository’s Apache-2.0 WITH LLVM-exception license. [Repository license](../../../../LICENSE)
